"""Standalone finite minimax tests for a product cut in Maker--Breaker.
Python 3.10+. No SAT package or external data needed. Do not use -O.
"""
from functools import lru_cache
from itertools import product
from collections import Counter
import random
import time

def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask-1

def minimal(edges):
    acc=[]
    for e in sorted(set(edges)):
        if not any(t&e==t for t in acc):
            acc.append(e)
    return tuple(acc)

@lru_cache(maxsize=220000)
def win(G):
    """True iff Breaker can always stop Maker, before a Maker turn."""
    if not G:return True
    if any(e.bit_count()<2 for e in G):return False
    U=0
    for e in G:U|=e
    for b in bits(U):
        if not any(win(minimal(e & ~b for e in G if not e & w)) for w in bits(U ^ b)):
            return False
    return True

def join(G,P,H,Q,n):
    # n real cells in the first block, no shared real or auxiliary cells.
    return minimal((*G,*(h<<n for h in H),*(p|(q<<n) for p in P for q in Q)))

def stage(G,P,n,k):
    if k==0:return G
    if k==1:return minimal((*G,*(p|(1<<n) for p in P)))
    assert k==2
    return minimal((*G,*P))

def highest(G,P,n):
    for i in range(2,-1,-1):
        if win(stage(G,P,n,i)):return i
    return -1

def antichains(n):
    ans={()}
    for e in range(1,1<<n):
        ans.update([x+(e,) for x in ans if not any(a&e==a for a in x)])
    return sorted(ans)

def products(n=3):
    data=antichains(n)
    classes=[(x,y,highest(x,y,n))for x in data for y in data]
    stats=Counter()
    for G,P,a in classes:
        for H,Q,b in classes:
            E=join(G,P,H,Q,n)
            assert win(E)==(a+b>=2),(n,G,P,H,Q,a,b)
            stats[a,b]+=1
    print('PASS Cartesian cut',len(data),len(classes),sum(stats.values()),sorted(stats.items()),flush=True)

def random_game(r,n,edge_min,limit):
    return minimal(sum(r.sample([1<<i for i in range(n)],r.randint(edge_min,n)))for j in range(r.randint(0,limit)))

def trials(count=2100):
    r=random.Random(2800321);hist=Counter()
    for _ in range(count):
        n=r.randint(2,6);m=r.randint(2,6)
        G=random_game(r,n,2,n+1);H=random_game(r,m,2,m+1)
        P=random_game(r,n,1,n);Q=random_game(r,m,1,m)
        a=highest(G,P,n);b=highest(H,Q,m)
        assert win(join(G,P,H,Q,n))==(a+b>=2)
        hist[a,b]+=1
    print('PASS randomized cuts',count,flush=True)

def tile_table(G,L,R,n):
    table=[]
    for i in range(3):
        H=stage(G,L,n,i)
        row=[win(stage(H,R,n+1,j)) for j in range(3)]
        table.append(row)
    return table

def intervals(tables):
    labels={0}
    for i,T in enumerate(tables):
        # Incoming demand on this tile after reconciling the preceding seam.
        out={j for a in labels for j in range(3) if T[a][j]}
        if not out:return False
        labels={2-j for j in out}
    return True

def literal(tiles,n):
    edges=[]
    for i,(G,L,R) in enumerate(tiles):
        edges.extend(e<<(i*n)for e in G)
        if i:
            edges.extend((p<<((i-1)*n))|(q<<(i*n)) for p in tiles[i-1][2] for q in L)
    return minimal(edges)

def chains(cnt=850):
    r=random.Random(120378)
    stats=Counter()
    for _ in range(cnt):
        n=r.choice([2,3]);k=r.choice([3,4,5])
        tiles=[(random_game(r,n,2,3),random_game(r,n,1,3),random_game(r,n,1,3))for j in range(k)]
        tables=[tile_table(*t,n)for t in tiles]
        a=intervals(tables)
        assert win(literal(tiles,n))==a,(n,tiles,tables)
        stats[k,a]+=1
    print('PASS random chains',cnt,sorted(stats.items()),flush=True)

def identical(n=3):
    A=antichains(n);ct=Counter()
    for G,L,R in product(A,repeat=3):
        q=tile_table(G,L,R,n)
        can=any(q[i][2-i]for i in range(3))
        assert intervals([q]*3)==can
        # if no complementary feasible pair, a run of three copies is impossible
        if not can:
            u=next(k for k in range(1,4)if not intervals([q]*k))
            ct[u]+=1
        else:ct['ok']+=1
    print('PASS repeated-block cutoff',len(A)**3,dict(ct),flush=True)

if __name__=='__main__':
    if not __debug__:raise ValueError('Run without -O')
    t=time.time()
    products();trials();chains();identical()
    print('seconds',round(time.time()-t,2))
