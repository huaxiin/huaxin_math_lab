"""Integer discharging estimates for independent parts of sizes <=5 and <=6.

Python 3.10+, standard library. Does not import the search code or the
strategy tables. Enumerates embeddings by *stepping* along the four
directions, and checks windows as actual sets of grid points.  Horizontal
translation is the only symmetry quotient used for the pair and triangle.
"""
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter

DIR=((1,0),(0,1),(1,1),(-1,1))
TARIFFS={
    7: ((17,)*7,(5,)*7,(25,),(30,)),
    10: ((0,41,86,119,119,119,119,86,41,0),
         (0,13,27,31,31,31,31,27,13,0),(18,60,60,18),(33,60,60,33))
}

def step(p,d,j):
    x,y=p
    dx,dy=DIR[d]
    return (x+dx*j,y+dy*j)

def verify(h):
    c,q,v,t=TARIFFS[h]
    fees=(q,v,t,t)
    assert len(c)==len(q)==h and len(t)==len(v)==h-6
    assert min(c+q+v+t)>=0
    counts=Counter()
    least={}

    @lru_cache(None)
    def along(p,d):
        return frozenset(z for j in range(-6,7)if j!=0
                         and 0<=(z:=step(p,d,j))[1]<h)

    @lru_cache(None)
    def windows(p):
        """The actual sevens incident with p, named by origin and direction."""
        table={}
        for d in range(4):
            for i in range(7):
                origin=step(p,d,-i)
                if 0<=origin[1]<len(fees[d]):
                    table[origin,d]=fees[d][origin[1]]
        return table

    @lru_cache(None)
    def contains(segment):
        it=iter(segment)
        hit=set(windows(next(it)))
        for p in it:hit.intersection_update(windows(p))
        assert hit,segment
        return frozenset(hit)

    def check(name,points,goals):
        cells=set(points)
        assert len(cells)==len(points)
        money=sum(c[p[1]]for p in points)
        hit=set()
        for g in goals:
            assert set(g)<=cells and len(g)>=2
            hit.update(contains(g))
        cost=sum(fees[d][y] for ((x,y),d)in hit)
        assert money>=cost,(name,points,goals,money,cost)
        counts[name]+=1
        least[name]=min(least.get(name,money),money-cost)

    for y in range(h):
        a=(0,y)
        for A in range(4):
            for b in along(a,A):
                check("pair",(a,b),[(a,b)])
                for B,C in permutations(set(range(4))-{A},2):
                    for z in along(a,B)&along(b,C):
                        for u in along(a,B)&along(z,B):
                            for r in along(b,C)&along(z,C): # r is v in the paper
                                core=(a,b,z,u,r)
                                base=[(a,b),(a,z,u),(b,z,r)]
                                check("core",core,base)
                                if h==7:continue
                                # Group by the sixth point. Charge ALL
                                # eligible triples at this point, even
                                # without any local defense assumption.
                                extra={}
                                for i,j in [(3,4),(0,4),(1,3),(2,3),(2,4)]:
                                    p,s=core[i],core[j]
                                    for D in range(4):
                                        if s not in along(p,D):continue
                                        for w in (along(p,D)&along(s,D)).difference(core):
                                            extra.setdefault(w,[]).append((p,s,w))
                                for w,goals in extra.items():
                                    check("sixth",core+(w,),base+goals)
        if h==7:continue
        # With four triples of degree two, the vertical, up-diagonal and
        # down-diagonal must all cross the horizontal. Choose those three
        # crossings a,b,r in that order. All remaining crossings are forced.
        for b,r in permutations(along(a,0),2):
            if r not in along(b,0):continue
            for x in along(a,1)&along(b,2):
                for z in along(a,1)&along(r,3):
                    if z not in along(x,1):continue
                    for w in along(b,2)&along(r,3):
                        if w not in along(x,2)or w not in along(z,3):continue
                        check("four",(a,b,r,x,z,w),
                              [(a,b,r),(a,x,z),(b,x,w),(r,z,w)])
    total=sum(map(sum,fees))
    loss=6*(sum(q)+2*sum(t))
    gain=total-sum(c)
    assert gain>0
    n=loss//gain+1
    assert total*n-loss>sum(c)*n
    print("PASS",h,"counts",dict(counts),"min slacks",least)
    print("  demand",total,"* N -",loss,"capacity",sum(c),"* N")
    print("  at N =",n,":",total*n-loss,">",sum(c)*n)
    return counts,least

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not use -O")
    for h in TARIFFS:verify(h)

