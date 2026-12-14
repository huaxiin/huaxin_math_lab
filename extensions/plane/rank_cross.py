"""Finite cross-checks for the sharp matroid bounds in rank.md.
Run with standard Python 3.10+. The analytic proof does not rely on enumeration.
"""
from itertools import combinations,product
from collections import Counter
def check(b):
    if not b:raise AssertionError('check failed')
def bit(x,y):return 1<<(4*y+x)
def points(y,d):
    return sum(bit(x,y+(x if d==1 else 3-x if d==-1 else 0))for x in range(4))
def lines(h):
    return { (d,y):points(y,d)for d in (0,1,-1) for y in range(h if d==0 else h-3) }
def selected(fam,word):
    return [k for j,k in enumerate(fam)if word>>j&1]
def template(start,n,lo,hi):
    z=set()
    for k in range(n):
        i=start+4*k
        z.update((d,i+j)for d in (-1,1) for j in (0,1))
        z.update(((0,i+1),(0,i+3)))
    if lo:z.add((0,start))
    if hi:z.add((0,start+4*n))
    return frozenset(z)
def catalogue(h):
    fam=lines(h)
    seq=list(fam.values())
    words={template(s,n,l,r):(s,n,l,r)for n in range(1,(h-1)//4+1)
           for s in range(h-4*n)for l,r in product(range(2),repeat=2)}
    hits=set();parity=0;counts=Counter();reps={}
    for j in range(1,1<<len(seq)):
        parity^=seq[(j&-j).bit_length()-1]
        if parity.bit_count()>4:continue
        check(parity.bit_count()==4)
        word=j^(j>>1)
        if word.bit_count()<=1:continue
        W=frozenset(selected(fam,word));check(W in words)
        hits.add(W)
        counts[len(W)]+=1
        one=two=0
        for key in W:
            v=fam[key]
            check(not v&two)
            two|=v&one;one|=v
        check(two.bit_count()==2*len(W)-2)
        A={k:fam[k]&two for k in W}
        check(all(t.bit_count()>=2 for t in A.values()))
        reps[words[W]]=(A,two)
    check(hits==set(words))
    print('Board 4 x',h,'lines',len(seq),'subfamilies',1<<len(seq))
    print('All nonempty XOR weights >= 4. Nontrivial equality cases',len(hits),sorted(counts.items()))
    return fam,reps
def binary_rank(M):
    pivots={}
    for a in M:
        while a:
            p=a.bit_length()-1
            if p not in pivots:
                pivots[p]=a;break
            a^=pivots[p]
    return len(pivots)
def connected(A,U,remove):
    left=set(A)
    reach=A[left.pop()]&~remove
    while left:
        e=next((k for k in left if reach&A[k]),None)
        if e is None:return False
        left.remove(e)
        reach|=A[e]&~remove
    return reach==U&~remove
def verify():
    fam,F=catalogue(7)
    check(len(F)==12)
    for s,n,l,r in F:
        A,U=F[s,n,l,r]
        check(n==1)
        check(A[0,s+1]==points(s+1,0) and A[0,s+3]==points(s+3,0))
        check(A[1,s]==points(s,1)&~(0 if l else bit(0,s)))
        check(A[1,s+1]==points(s+1,1)&~(0 if r else bit(3,s+4)))
        check(U==sum(m<<(4*(s+i))for i,m in enumerate([9*l,15,6,15,9*r])))
        # Only the circuits of the core are known. For all other lines,
        # use the entire line as an upper bound for its possible support.
        G=fam|A
        def bound(del_lines):
            B=0
            for e,c in G.items():
                if e not in del_lines:B|=c
            return len(G)-len(del_lines),B
        hit={(0,s+1)}
        if s in (0,2):
            y,extend=(0,l)if s==0 else (6,r)
            m,B=bound(hit|(set() if extend else {(0,y)}))
            check(m*2>B.bit_count())
            continue
        for y,z,d,t in [(0,1,0,l),(6,5,3,r)]:
            m,B=bound(hit|{(0,y)})
            check(m==13 and B==((1<<28)-1)^(6<<(4*y)))
            m,B=bound(hit|{(0,y),(1,d),(-1,d)}|(set()if t else {(0,z)}))
            check(m==10+t and B==((1<<28)-1)^(15<<(4*y))^((6 if t else 15)<<(4*z)))
        for x in (1,2):
            rem=sum(bit(x,y)for y in (2,3,4))
            check(connected(A,U,rem))
    for a,b in combinations(F,2):
        A,U=F[a];B,V=F[b]
        if abs(a[0]-b[0])<=1:
            check(any(A[k]!=B[k]for k in A.keys()&B.keys()))
        else:
            H=points(3,0)
            check(U&V==H and H in A.values()and H in B.values())
    print('PASS uniqueness, boundaries, tight flat sizes and graph connectivity')
    # The two consecutive seven-row restrictions on 4 x 8 must conflict.
    _,F8=catalogue(8)
    for a,b in product(F8,repeat=2):
        if a[0]==1 and b[0]==2:
            A,U=F8[a];B,V=F8[b]
            check(any(A[k]!=B[k] for k in A.keys()&B.keys()))
    print('PASS consecutive seven-row restrictions conflict')
    # Sharpness at height 7 for horizontal and diagonal goals only.
    G=fam|F[1,1,0,0][0]
    check(len(G)==15 and all(0<c and not c&~fam[k] for k,c in G.items()))
    m=0xa333353
    order=[(1,0),(0,0),(1,1),(0,2),(1,2),(0,3),(-1,0),(0,1),(-1,1),(0,4),(1,3),(0,6),(-1,3),(0,5)]
    for sign,B in [(1,m),(-1,((1<<28)-1)^m)]:
        for d,i in order:
            check((G[sign*d,i]&B).bit_count()==1)
            B&=~G[sign*d,i]
        check(not B)
    check(m.bit_count()==14)
    dims=[binary_rank(c&u for c in G.values())for u in (-1,m,~m)]
    check(dims==[14]*3)
    print('PASS dimensions of span and its two projections',dims)
if __name__=='__main__':verify()
