"""Ordinary rectangles: exact residuals, small games and forced-pair extensions."""
from collections import Counter
from functools import cache
from itertools import product,combinations

FIVE=(
    '..BBBBB',
    'W.BWBBW',
    'B..WWBW',
    'WBWBWWW',
    'WBBWBWW',
    'BBWWWBW',
    'WBBBWWB',
)
SIX=(
    '..BBBB.W',
    'W.BWWBWB',
    'WBBBBWWW',
    'BBW.WWBW',
    'BBBWBWBW',
    'W.WWWBBW',
    'BBWWWWBB',
)
EXTRA=('W.WW','W.WW','WBWW','WBBB','WBBB','WBBB','WBBB')

def grid(f,h=7):
    assert h>=7 and (h-7)%4==0 and f>=5
    core=FIVE if f%2 else SIX
    k=(f-5)//2
    rows=[s+q*k for s,q in zip(core,EXTRA)]
    n=len(rows[0])
    pad=['W'*n]+[''.join('W' if x%3==j else 'B' for x in range(n)) for j in range(3)]
    return rows+pad*((h-7)//4)

def lines(n,h):
    for dx,dy in [(1,0),(0,1),(1,1),(-1,1)]:
        for y in range(h-6*dy):
            for x in range(max(0,-6*dx),n-max(0,6*dx)):
                yield tuple(x+i*dx+n*(y+i*dy) for i in range(7))

def actual(rows):
    h=len(rows);n=len(rows[0])
    assert all(len(t)==n for t in rows)
    buf=''.join(rows)
    count=Counter(buf)
    assert count['W']==count['B'] and set(buf)<={'W','B','.'}
    empty=[j for j,t in enumerate(buf) if t=='.']
    labels={j:1<<i for i,j in enumerate(empty)}
    edges=list(lines(n,h))
    assert len(edges)==max(0,n-6)*h+max(0,h-6)*n+2*max(0,n-6)*max(0,h-6)
    live=[e for e in edges if not any(buf[j]=='W' for j in e)]
    residuals=tuple(sorted(sum(labels.get(j,0) for j in e) for e in live))
    assert all(t for t in residuals)
    return count,empty,residuals

def points(v):
    while v:
        x=v&-v
        yield x
        v^=x

@cache
def paired(es):
    if not es:return True
    e=min(es,key=int.bit_count)
    for a,c in combinations(points(e),2):
        p=a|c
        if paired(tuple(sorted(g&~p for g in es if g&p!=p))):return True
    return False

@cache
def distance(f,es):
    # exact number of additional rounds to a covering matching, or infinity
    if paired(es):return 0
    if any(g.bit_count()<=1 for g in es):return float('inf')
    L=0
    for x in points(f):
        opts=[distance(f^x^y,tuple(sorted(g&~x for g in es if not g&y))) for y in points(f^x)]
        L=max(L,1+min(opts))
    return L

def check(f,h):
    rows=grid(f,h)
    n=len(rows[0])
    count,empty,es=actual(rows)
    assert count['.']==f
    # Independent geometric decomposition: first 7 or 8 columns versus added gadgets.
    left=7 if f%2 else 8
    core=tuple(sorted(j for j in empty if j%n<left))
    anc=tuple(sorted(j for j in empty if j%n>=left))
    assert len(core)==(5 if f%2 else 6)
    f0=sum(1<<empty.index(j) for j in core)
    main=tuple(e for e in es if f0&e)
    assert all((e&~f0)==0 for e in main)
    if f%2:
        a,b,d,c2,c3=[1<<empty.index(j) for j in core]
        # c2 is e=(1,2), c3 is c=(2,2) in the figure.
        assert set(main)=={a|b,a|d|c3,b|d|c2}
    else:
        assert len(main)==4 and all(e.bit_count()==3 for e in main)
        assert all((a&b).bit_count()==1 for a,b in combinations(main,2))
        assert all(sum(bool(x&g) for g in main)==2 for x in points(f0))
    assert distance(f0,main)==1
    spare=tuple(e for e in es if not f0&e)
    assert len(spare)*2==len(anc) and all(g.bit_count()==2 for g in spare)
    assert all(a&b==0 for a,b in combinations(spare,2))
    if f<=11:assert distance((1<<f)-1,es)==(f-3)//2
    return (h,n,count['B'],f,len(es),(f-3)//2)

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    for f in [5,6,7,8,9,10,11,12,13,18,35,64,105]:
        for h in (7,11,27,47):
            out=check(f,h)
            if h in (7,27) and f in (5,6,7,8,11,35,105):
                print('PASS h,n,black,f,live,deadline',*out,flush=True)
    print('PASS direct minimax for f<=11, geometry for all 52 rectangles')

if __name__=='__main__':main()

