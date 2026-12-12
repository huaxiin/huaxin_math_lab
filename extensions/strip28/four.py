from functools import lru_cache
from collections import Counter
from itertools import product
from operator import or_
from functools import reduce
def need(ok,msg='mismatch'):
    if not ok:raise ValueError(msg)
def bits(a):
    while a:
        z=a&-a
        yield z
        a-=z
def forms():
    return product(range(2,7),repeat=4)
def diag(d):
    return (3,1,2,0)[d]
def opposite(v):
    P,d=v
    return tuple(8-p for p in P),diag(d)
def flip(v):
    P,d=v
    return P[::-1],(0,2,1,3)[d]
def edge(*points):return sum(1<<x for x in points)
def front(v):
    P,d=v
    grid=[15<<(4*y)for y in range(4)]+[edge(0,5,10,15),edge(3,6,9,12)]
    grid+=[edge(2,5,8),edge(1,6,11)]
    if d&1:grid.append(edge(1,4))
    if d&2:grid.append(edge(2,7))
    for x,p in enumerate(P):
        if p<=4:grid.append(edge(*(x+4*j for j in range(p))))
    return tuple(sorted(grid))
@lru_cache(maxsize=300000)
def safe(g):
    if not g:return True
    if any(not (e&(e-1))for e in g):return False
    active=reduce(or_,g)
    for b in bits(active):
        for w in bits(active^b):
            f=tuple(sorted(e&~b for e in g if not e&w))
            if safe(f):break
        else:return False
    return True
def profile(P):
    p,d=P
    return tuple(min(i,5)for i in p),d
def guards():
    return [(p,d)for p in forms()for d in range(4)]
def weaker(a,b):
    return (a[1]&b[1])==a[1] and all(i>=j for i,j in zip(a[0],b[0]))
def active():
    opt=guards()
    need(len(opt)==2500)
    labels=sorted(set(map(profile,opt)))
    value={p:safe(front(p))for p in labels}
    keep=[x for x in opt if value[profile(x)] and value[profile(opposite(x))]]
    need(len(keep)==66,'four-row filter')
    need(all(opposite(x)in keep and flip(x)in keep for x in keep))
    print('PASS front four rows, 2500 labelled seams,',len(keep),'survivors,',len(set(min(x,opposite(x),flip(x),flip(opposite(x)))for x in keep)),'orbits',flush=True)
    return value,keep
def antichain(v):
    W=[a for a in v if v[a]and not any(t!=a and v[t]and weaker(a,t)for t in v)]
    B=[a for a in v if not v[a]and not any(t!=a and not v[t] and weaker(t,a)for t in v)]
    return W,B
if __name__=='__main__':
    codes,keep=active()
    print(Counter(codes.values()),'cache',safe.cache_info(),flush=True)
    A,B=antichain(codes)
    print('bounds',len(A),len(B),'multiplicities',Counter(z[1]for z in keep),flush=True)
    print(A,flush=True);print(B,flush=True)

