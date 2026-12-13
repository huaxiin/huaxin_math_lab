"""Small comparisons for games formed by ordered lists meeting only at their ends.
This file checks examples by minimax. It does not enumerate arbitrary boards.
"""
from collections import Counter
from itertools import combinations,product,permutations
from functools import lru_cache
from intervals import minimal,antichains

@lru_cache(120000)
def win(f):
    if not f:return False
    if f[0]==0 or min(g.bit_count() for g in f)==1:return True
    pair=next((g for g in f if g.bit_count()==2),None)
    if pair:
        x=pair&-pair
        y=pair^x
        if any(win(minimal(g&~p for g in f if not g&q)) for p,q in [(x,y),(y,x)]):return True
    u=Counter(1<<i for g in f for i in range(g.bit_length()) if g>>i&1)
    for x in sorted(u,key=u.get,reverse=True):
        if pair and x&pair:continue
        if all(win(minimal(g&~x for g in f if not g&y)) for y in sorted(u,key=u.get,reverse=True) if x!=y):
            return True
    return False

def game(lists): # ordered points and interval index masks
    f=[]
    for p,raw in lists:
        for g in raw:f.append(sum(1<<i for j,i in enumerate(p) if g>>j&1))
    return minimal(f)

def compress(lists):
    # (i,j,s) labels edges. s is true for a path with a shifted triple.
    edges=[]
    for p,g in lists:
        if any(x.bit_count()<2 for x in g):raise ValueError('No singletons')
        start=0
        for z in range(len(p)):
            if z+1!=len(p) and 3<<z not in g:continue
            if z>start and (z-start)%2==0 and all(7<<i in g for i in range(start,z,2)):
                edges.append((p[start],p[z],any((7<<i) in g for i in range(start+1,z-1,2))))
            if z+1<len(p):edges.extend([(p[z],p[z+1],False)]*2)
            start=z+1
    return edges

def components(e):
    keep=list(e)
    while keep:
        g=[keep.pop()]
        v={*g[0][:2]}
        while True:
            nxt=[r for r in keep if r[0] in v or r[1] in v]
            if not nxt:break
            for r in nxt:keep.remove(r); g.append(r);v.update(r[:2])
        yield g,v

def forecast(lists):
    for g,v in components(compress(lists)):
        if len(g)<=len(v):continue
        common=[x for x in v if all(len(h)<len(w) for h,w in components([r for r in g if x not in r[:2]]))]
        if len(common)<2:return True
        for i,r in enumerate(g):
            if r[2] and any(r[0] in w and r[1] in w for h,w in components(g[:i]+g[i+1:])):
                return True
    return False

def path(a,b,m=1,mark=0):
    return a,b,m,mark

def build(rows):
    i=1+max(max(a,b)for a,b,*_ in rows)
    f=[]
    for a,b,m,mark in rows:
        if m==0:f.append(((a,b),(3,)));continue
        p=(a,*range(i,i+2*m-1),b)
        i+=2*m-1
        g=tuple(7<<j for j in range(2*m-1) if j%2==0 or mark>>((j-1)//2)&1)
        f.append((p,g))
    return f

def test():
    count=Counter()
    def check(q,group):
        t=forecast(q)
        z=win(game(q))
        if z!=t:raise ValueError(('Mismatch',q,game(q),compress(q),z,t))
        count[group,z]+=1
    for k in range(2,8):
        for f in antichains(k):
            if any(g.bit_count()<2 for g in f):continue
            for a in ([],[path(0,k-1,0)],[path(0,k-1),path(0,k-1)]):
                q=[((0,k-1),(3,))] if len(a)==1 else [((0,k+i,k-1),(7,))for i in range(len(a))]
                check([(tuple(range(k)),f)]+q,'ends')
    for n in (3,4):
        slots=list(combinations(range(n),2))
        for c in product(range(4),repeat=len(slots)):
            links=[path(a,b,k-1,int(k==3)) for (a,b),k in zip(slots,c) if k]
            if not links or sum(2*(k-1)-1 for k in c if k>1)>10:continue
            check(build(links),'graph')
    for n in (2,3,4,5):
        for spec in product([(0,0),(1,0),(2,0),(2,1),(3,1),(3,3)],repeat=n):
            if sum(max(0,2*m-1)for m,t in spec)>11:continue
            if any(spec[i]>spec[i+1]for i in range(n-1)):continue
            check(build([path(0,1,m,t)for m,t in spec]),'parallel')
    print(sum(count.values()),dict(count))
    for t in (0,1):
        a=build([(0,1,0,0),(0,1,2,t)])
        print('base + path, shift',t,'Maker wins',win(game(a)))
if __name__=='__main__': test()

