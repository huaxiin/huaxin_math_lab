"""Independent finite checks for First replies. Only the standard library.

This script checks the examples and finite reductions. The unbounded results
are established in the companion paper and Lean sources, not by sampling.
"""
from pathlib import Path
from itertools import combinations, product
from collections import Counter
import re

ROOT = Path(__file__).resolve().parent
DIR = ((1,0),(0,1),(1,1),(1,-1))
ZERO = (0,0)


def add(x, step, k=1):
    return x[0]+k*step[0], x[1]+k*step[1]


def sub(y, x):
    return y[0]-x[0], y[1]-x[1]


def on_line(o, v, z):
    return (z[0]-o[0])*v[1] == (z[1]-o[1])*v[0]


def neighbours(x):
    return {add(x,d,k) for d in DIR for k in (-1,1)}


def replay(pairs):
    """Verify every prescribed response on an entirely blank carrier."""
    taken = {}
    for x, y in pairs:
        assert y in neighbours(x)
        assert not any(on_line(x,sub(y,x),z) for z in taken)
        taken[x] = 'B'
        taken[y] = 'W'
    return taken


def test_five():
    pairs = [((6,0),(7,1)),((5,0),(5,-1)),((4,0),(5,1)),
             ((2,0),(3,-1)),((1,0),(1,1))]
    board = replay(pairs)
    assert on_line((2,0),(1,-1),(1,1))
    assert ''.join(board.get((i,0),'.') for i in range(8)) == '.BB.BBB.'
    board[3,0] = 'B'
    for white in [None] + [(i,0) for i in (0,7)]:
        final = (7,0) if white == (0,0) else (0,0)
        assert final not in board and final != white
        start = int(final == (7,0))
        assert all((i,0)==final or board.get((i,0))=='B' for i in range(start,start+7))
    print('PASS five moves, reversed-order obstruction and the two open ends.')


def test_sequences(d):
    """All choices on seven consecutive sites, including repeated tips.

    For each of 6^7 choices, find the order via bit masks of the incidences
    of earlier tips on later carriers. With duplicate tips the two carriers
    at the shared tip must differ so that the no-white fork is available.
    """
    xs = [add(ZERO,DIR[d],k) for k in range(7)]
    choices = [sorted(y for y in neighbours(x) if not on_line(x,DIR[d],y)) for x in xs]
    assert all(len(row)==6 for row in choices)
    # Bit j is set when this white tip would disable guard j with that choice.
    link = [[[[int(i!=j and on_line(xs[j],sub(tip,xs[j]),y)) << j
               for tip in choices[j]] for j in range(7)]
             for y in choices[i]] for i in range(7)]
    repeated = ordered = 0
    for pick in product(range(6), repeat=7):
        tips = tuple(choices[i][p] for i,p in enumerate(pick))
        if len(set(tips))<7:
            i,j = next((i,j) for i,j in combinations(range(7),2) if tips[i]==tips[j])
            assert not on_line(xs[i],sub(tips[i],xs[i]),xs[j])
            repeated += 1
            continue
        edges = [sum(link[i][p][j][q] for j,q in enumerate(pick)) for i,p in enumerate(pick)]
        left = 127
        while left:
            cut = sum(1<<i for i in range(7) if (left>>i)&1 and not edges[i]&left)
            assert cut, (xs,tips,left)
            left ^= cut
        ordered += 1
    assert repeated+ordered==6**7
    print('PASS seven-site stress test',DIR[d], 'ordered',ordered,'repeated',repeated)


def sample(n):
    """Build samples directly from the rectangular geometry."""
    assert n in (6,7)
    width = 12 if n==6 else 28
    inside = set(product(range(width), range(n)))
    N = []
    for i,d in enumerate(DIR):
        for x in sorted(inside):
            if d[1]==0 and x[0]%n:
                continue
            cells = [add(x,d,k) for k in range(n)]
            if all(y in inside for y in cells):
                N.append((i,cells))
                if n==6:
                    for z in (add(x,d,-1),add(x,d,6),*neighbours(x),*neighbours(cells[-1])):
                        assert -1<=z[0]<=12 and -1<=z[1]<=6
    counts=Counter(d for d,_ in N)
    assert [counts[k] for k in range(4)]==([12,12,7,7] if n==6 else [28,28,22,22])
    assert len({(d,x) for d,g in N for x in g})==len(N)*n
    assert 2*(len(N)-1)>len(inside)
    print('PASS sample',width,n,'counts',list(counts.values()),'total sites',len(inside))


# y increases from the first row upwards, as in the coordinate convention.
LABELS = ("--/\\//","/\\**|/","\\|**|\\","-|\\/\\-","|/\\--|","|\\/--|")
def arm(p):
    return '-|/\\*'.index(LABELS[p[1]%6][p[0]%6])


def mate(p,d):
    ans = [add(p,DIR[d],k) for k in (-1,1) if arm(add(p,DIR[d],k)) in (d,4)]
    assert len(ans)==1
    return ans[0]


def test_period():
    marks = set()
    for x in product(range(6), repeat=2):
        if arm(x)!=4:
            y=mate(x,arm(x))
            marks.add(tuple(t%6 for t in y))
        for d,v in enumerate(DIR):
            word = [add(x,v,k) for k in range(7)]
            assert sum(arm(y) in (d,4) for y in word[:6]) == 2
            assert any(arm(y) in (d,4) and mate(y,d) in word for y in word)
    assert len(marks)==32
    attacks=[(4,1),(5,4),(4,3),(5,1),(6,5),(6,1),(7,1),(7,6)]
    replies=[(4,2),(5,5),(5,2),(4,0),(6,4),(5,0),(6,2),(6,6)]
    assert replies==[mate(x,arm(x)) for x in attacks]
    board=replay(list(zip(attacks,replies)))
    O=(2,1)
    arms=[]
    for d in (DIR[0],DIR[2]):
        row=[add(O,d,k)for k in range(-1,7)]
        assert ''.join(board.get(x,'.') for x in row)=='...BBBB.'
        arms.append(set(row)-{O})
    assert not arms[0]&arms[1]
    print('PASS periodic witness, 32 distinct tips, 144 windows, two live threats after move nine.')


def test_wings():
    total=0
    for sign in (-1,1):
        for axis in DIR[:2]:
            U,H=DIR[2],axis
            end=add(ZERO,U,-sign)
            for i,j in product(range(1,6),range(2,6)):
                x=add(ZERO,H,-sign*i)
                z=add(ZERO,U,sign*j)
                for y in neighbours(x):
                    if on_line(ZERO,H,y):
                        continue
                    assert not on_line(ZERO,U,y) or y==end
                    for w in neighbours(z):
                        if on_line(ZERO,U,w):
                            continue
                        assert not on_line(ZERO,H,w)
                        assert not on_line(z,sub(w,z),x)
                        assert not on_line(z,sub(w,z),y)
                        total+=1
    assert total==4*5*4*36
    print('PASS geometry of the two attacking wings',total,'ordered local tests.')


def fee(a,b,c,e,diagonal):
    if diagonal:
        return int((b>1 and c>1) or a==b==1 or c==e==1)
    return 2*int(c==2 or c==e==1)


def test_prices():
    domain=list(product(range(1,6), repeat=3))
    nodes=[(a,b,c) for a,b,c in domain if a+b<=6 and b+c<=6]
    edges=[(a,b,c,e) for a,b,c in nodes for e in range(1,6) if c+e<=6
           and min(a+b+c,b+c+e)<=7]
    assert len(nodes)==55 and len(edges)==175
    text = (ROOT/'GapPrice.lean').read_text(encoding='utf8')
    rows = re.findall(r'\| (\d), (\d), (\d) => \((\d),(\d)\)',text)
    lean = {(int(a),int(b),int(c)):(int(r),int(s)) for a,b,c,r,s in rows}
    assert sorted(lean)==sorted(nodes)
    text = (ROOT.parents[1]/'paper'/'complete-paper-zh.tex').read_text(encoding='utf8')
    rows=re.findall(r'^([1-5])&([1-5])&\$([^\$]+)\$&\$([^\$]+)\$',text,re.M)
    assert len(rows)==15
    tex={}
    for a,b,u,v in rows:
        hv,dd=([int(x) for x in re.findall(r'\d',seq)] for seq in (u,v))
        assert len(hv)==len(dd)==6-int(b)
        for c,pair in enumerate(zip(hv,dd),1):
            tex[int(a),int(b),c]=pair
    assert tex==lean
    for diag in (False,True):
        # Bellman inequalities, traversed in reverse order for independence.
        W={s:2*s[1]-2 for s in nodes}
        for i in range(len(nodes)+1):
            old=W.copy()
            for a,b,c,e in reversed(edges):
                t=b,c,e
                W[t]=max(W[t],W[a,b,c]+fee(a,b,c,e,diag)+2*c-6)
            if old==W:break
        else:raise ValueError('no fixed point')
        for (a,b,c),k in W.items():
            assert 2*b-2<=k<=8 and k==lean[a,b,c][diag]
            assert 4*b-10<=a+2*b-c<=10
        for a,b,c,e in edges:
            assert fee(a,b,c,e,diag)<=6-2*c+W[b,c,e]-W[a,b,c]
            assert 12-a-b-c-e==12-4*c+(b+2*c-e)-(a+2*b-c)
    # These rejected transitions would create two different final holes.
    tested=0
    for a,b,c in nodes:
        for e in range(1,7-c):
            if (a,b,c,e)in edges:continue
            pts={-a-b,-b,0,c,c+e}
            assert pts & set(range(1-a-b,8-a-b))=={-b,0}
            assert pts & set(range(1-b,8-b))=={0,c}
            tested+=1
    print('PASS price certificate 55 states, 175 transitions,',tested,'local fork exclusions, both schedules match the paper and Lean.')


def test_cycle():
    goals=[{i,(i+1)%5,(i+2)%5} for i in range(5)]
    def ok(state):
        for i,g in enumerate(goals):
            if 'W' not in {state[j] for j in g} and (state[i]=='B' or state[(i+1)%5]=='B'):
                return False
        return True
    def safe(state):
        return all(not all(state[j]=='B' for j in g) for g in goals)
    valid=moves=0
    assert ok('.....')
    for state in product('BW.',repeat=5):
        if not ok(state):continue
        assert safe(state)
        valid+=1
        for i,cell in enumerate(state):
            if cell!='.':continue
            s=list(state)
            s[i]='B'
            if s[(i+1)%5]=='.':
                s[(i+1)%5]='W'
            elif s[(i+1)%5]=='B' and 'W' not in {s[j] for j in goals[i-1]}:
                assert s[i-1]=='.'
                s[i-1]='W'
            assert ok(s) and safe(s)
            moves+=1
    pairs=[set(t) for t in combinations(range(5),2)]
    assert max(sum(s<=g for g in goals) for s in pairs)==2
    for s,t in combinations(pairs,2):
        if not s&t:assert not all(s<=g or t<=g for g in goals)
    print('PASS five-cycle distinction',valid,'admissible states',moves,'legal attacks.')


def examples():
    for s,answer in [(100,(845,869,848)),(500,(26445,27200,27765)),(1000,(108445,111543,114353))]:
        computed=tuple(-((b*2*s-a*s*s)//c) for a,b,c in [(1,12,9),(4,48,35),(2,28,17)])
        assert answer==computed
    assert 4*((12*(1000//6)-20+2)//3)==2632
    print('PASS finite numerical examples.')


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    test_five()
    sample(6)
    sample(7)
    test_period()
    test_wings()
    test_prices()
    test_cycle()
    examples()
    for d in (0,2):
        test_sequences(d)
    print('PASS first replies finite checks.')


if __name__=='__main__':
    main()

