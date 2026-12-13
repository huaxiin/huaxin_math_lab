"""Exact census for the minimum-density cylinders. Standard library only.
Each live horizontal or diagonal gets a disjoint unordered pair.
The projection forgets the owner of a used cell only after aggregating
over every possible allocation, counting each black set just once.
"""
from itertools import combinations
from collections import Counter,defaultdict
from math import comb,gcd
import csv,sys
from pathlib import Path

if not __debug__:raise SystemExit("Enable assertions")
S='.13.02.'
L='b.3.02.1d..02.13.a.2.13.0c..13.02.'
def run(j):
    w=L+j*S
    n=len(w)
    def cells(y):
        c=w[y%n]; d=w[(y-1)%n]
        return {4*y+x for x in range(4) if c!=str(x) and chr(97+x) not in (c,d)}
    def line(y,s):
        return tuple(4*(y+((3-x if s<0 else x) if s else 0))+x for x in range(4))
    def active(t):return all(w[(i//4)%n]!=str(i%4) for i in t)
    def goal(y,s):
        t=line(y,s)
        if not active(t):return ()
        return tuple(i for i in t if i in cells(i//4))
    # All live goals entirely inside the 31 rows -2 through 28.
    es=[goal(y,s) for y in range(-2,29) for s in (-1,0,1) if s==0 or y<=25]
    core=[e for e in es if e]
    busy=set().union(*core)
    assert len(core)==49 and len(busy)==98
    assert (set().union(*(cells(y) for y in range(-2,29))) - busy)=={-7,17,90,114}
    # The next forced zone starts 34+7j rows later.
    busy|={i+4*n for i in busy}
    rest=[]
    for y in range(26,n-2):
        for d in [-1,0,1]:
            if not d and y<=28:continue
            e=goal(y,d)
            if not e:continue
            a=tuple(i for i in e if i not in busy)
            assert len(a)>=2 and all(28<=i//4<=n-2 for i in a)
            rest.append((y,d,a))
    assert len(rest)==5+9*j
    return core,[e[2] for e in rest]
def pairs(E):
    return [sum(1<<i for i in c) for c in combinations(E,2)]

def goals(edges,origin):
    return [tuple(i-4*origin for i in e) for e in edges]
def templates():
    core,g=run(1)
    # Between two forced regions there are two initial targets, j copies
    # of a seven-row period (nine targets), and three closing targets.
    head=goals(g[:2],28); period=goals(g[2:11],29); tail=goals(g[11:],36)
    for j in range(7):
        c,h=run(j)
        assert c==core and goals(h[:2],28)==head
        assert all(goals(h[2+9*i:11+9*i],29+7*i)==period for i in range(j))
        assert goals(h[-3:],29+7*j)==tail
    return goals(core,-2),head,period,tail
def shift(block,state,rows,project):
    """one block; state is a mask (tables) or a set of masks (black sets)"""
    current=Counter({state:1})
    future=[0]
    for e in reversed(block):
        future.append(future[-1]|sum(1<<i for i in e))
    future.reverse()
    high=0 if rows is None else -(1<<(4*rows))
    for i,e in enumerate(block):
        keep=future[i+1]|high
        pos=pairs(e)
        nxt=Counter()
        if not project:
            for u,c in current.items():
                for p in pos:
                    if not u&p:nxt[(u|p)&keep]+=c
        else:
            for states,c in current.items():
                groups=defaultdict(set)
                for u in states:
                    for p in pos:
                        if u&p:continue
                        active=(u|p)&keep
                        retired=(u|p)^active
                        groups[retired].add(active)
                for group in groups.values():nxt[frozenset(group)]+=c
        current=nxt
    if rows is None:return sum(current.values())
    def step(s):
        if project:return frozenset(i>>(4*rows) for i in s)
        return s>>(4*rows)
    assert all(all(u&~high==0 for u in (s if project else [s])) for s in current)
    out=Counter()
    for s,c in current.items():out[step(s)]+=c
    return out

def active_sequences(project):
    core,head,period,tail=templates()
    zero=frozenset([0]) if project else 0
    factor=shift(core,zero,None,project)
    assert factor==(1 if project else 20736)
    start=shift(head,zero,1,project)
    labels=list(start)
    trans={};end={}
    for s in labels:
        trans[s]=shift(period,s,7,project)
        end[s]=shift(tail,s,None,project)
        labels.extend(t for t in trans[s] if t not in labels)
        assert len(labels)<512
    def gen():
        cur=start
        while True:
            yield factor*sum(c*end[s] for s,c in cur.items())
            tmp=Counter()
            for s,c in cur.items():
                for t,n in trans[s].items():tmp[t]+=n*c
            cur=tmp
    return len(labels),gen()

data={
 'W':([1],[1,-1]),
 'B':([1,7437,5982],[1,-9786,2352934,914951]),
 'T':([82944,82944*5252,82944*5537],[1,-22680,5126108,-1619352])
}
def coeffs(which,n):
    p,q=data[which];a=[]
    for i in range(n+1):
        v=p[i] if i<len(p) else 0
        a.append(v-sum(q[j]*a[i-j] for j in range(1,min(i+1,len(q)))))
    return a
def recurrences():
    for project,name in [(True,'B'),(False,'T')]:
        dim,seq=active_sequences(project)
        n=max(dim+4,12)
        assert [next(seq) for _ in range(n+1)]==coeffs(name,n)
        # n>=dim+2 suffices: the degree-three residual is a matrix
        # coefficient of the same dim x dim transition. Cayley-Hamilton.
        print(name,'states',dim,'checked through j =',n)
def totals(name,M):
    a=coeffs(name,6*M)
    v=[1]+[0]*(6*M)
    out=[0]
    for m in range(1,M+1):
        v=[sum(a[k]*v[i-k] for k in range(i+1)) for i in range(6*M+1)]
        out.append(152*v[6*m])
    return out
def census(M=12):
    w,b,t=[totals(name,M) for name in 'WBT']
    assert w[1]==152 and b[1]==209253103220647934237233752
    assert t[1]==2013046089891602593648016225599488
    primitive=[0];orbits=[0]
    yield ['m','height','rounds','white_supports','white_supports_primitive','white_orbits','white_orbits_primitive','positions','pairing_tables']
    for m in range(1,M+1):
        assert w[m]==152*comb(7*m-1,m-1)
        prior=[d for d in range(1,m) if m%d==0]
        primitive.append(w[m]-sum(primitive[i] for i in prior))
        assert primitive[m]%(76*m)==0 and primitive[m]>0
        orbits.append(primitive[m]//(76*m))
        yield [m,76*m,40*m,w[m],primitive[m],orbits[m]+sum(orbits[i] for i in prior),orbits[m],b[m],t[m]]
def evalpoly(c,x,p):
    return sum(v*pow(x,i,p) for i,v in enumerate(c))%p
def branch_values():
    # Elementary good-reduction check used in the degree proof.
    for name,p in [('B',443),('T',397)]:
        assert all(p%i for i in range(2,p) if i*i<=p)
        n,d=data[name];n=[v//n[0] for v in n]
        assert d[-1]%p and n[-1]%p
        assert (n[1]**2-4*n[0]*n[2])%p
        v=[]
        for x in range(p):
            a=evalpoly(d,x,p);b=evalpoly(n,x,p)
            da=evalpoly([i*c for i,c in enumerate(d)],x,p)
            db=evalpoly([i*c for i,c in enumerate(n)],x,p)
            if ((6*a+da)*b-a*db)%p==0:
                assert x*a*b%p
                v.append((x,pow(x,6,p)*a*pow(b,-1,p)%p))
        assert len(v)==5 and len(set(y for x,y in v))==5
        print('critical',name,'mod',p,v)
if __name__=='__main__':
    recurrences()
    branch_values()
    path=Path(__file__).with_name('census.csv')
    rows=list(census())
    if '--write' in sys.argv:
        with path.open('w',newline='',encoding='utf8') as f:csv.writer(f).writerows(rows)
    with path.open(newline='',encoding='utf8') as f:
        assert list(csv.reader(f))==[list(map(str,r)) for r in rows]
    print('P76',rows[1])
    print('PASS: all three series and the census table.')

