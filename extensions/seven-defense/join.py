"""Recheck all openings, both geometries and the disjoint-block clock arithmetic.
The time inputs below are independently checked against the strategy files by check.py.
"""
from functools import lru_cache

CAPS = {7:(6,11), 8:(9,13), 9:(10,15), 10:(15,19)}
FIRST = {
    8: (8,13,[(0,1),(1,4),(4,1),(5,1),(8,4),(9,1),(12,4),(13,1),
              (16,4),(17,1),(20,4),(21,1),(24,4),(25,1),(28,4),(29,1)]),
    9: (9,14,[(0,1),(2,1)]),
    10: (14,19,[(0,1),(2,1),(4,1),(6,1),(9,1),(11,1),(12,4),(13,1),(18,8),(19,4),(21,15),(23,1),(24,15),(26,1),(30,1),(31,15),(34,14),(35,15),(38,14),(39,15)])}
UPPER = {14:17, 15:19, 16:21, 17:23, 18:25, 19:29, 20:34}

def ordinary(h):
    for y in range(h):
        for x in range(4):
            for dx,dy,k in ((1,0,4),(1,1,4),(1,-1,4),(0,1,7)):
                points=[(x+i*dx,y+i*dy) for i in range(k)]
                if all(0<=a<4 and 0<=b<h for a,b in points):
                    yield frozenset(a+4*b for a,b in points)


def cap(h):
    return [*ordinary(h), *[frozenset(x+4*y for y in range(4)) for x in range(4)],
            frozenset([1,4]), frozenset([1,6,11]), frozenset([2,5,8])]


@lru_cache(None)
def geometry(h,cut,flip):
    def coord(i,upper):
        t,x=divmod(i,4)
        x=3-x if flip else x
        y=cut+t if upper else cut-1-t
        return x+4*y
    lookup={}
    local=[]
    for upper,n in ((False,cut),(True,h-cut)):
        for g in cap(n):
            local.append(frozenset(coord(i,upper) for i in g))
        for i in range(4*n):
            lookup[coord(i,upper)]=(upper,i)
    if set(lookup)!=set(range(4*h)):
        raise ValueError('invalid partition')
    for f in ordinary(h):
        if not any(g<=f for g in local):
            raise ValueError(('unprotected',h,cut,flip,f))
    return lookup


def choices(h,opening):
    for a in CAPS:
        b=h-a
        if b not in CAPS:
            continue
        for flip in (False,True):
            upper,i=geometry(h,a,flip)[opening]
            m,n=(b,a) if upper else (a,b)
            options=[(*CAPS[m],None)]
            if m in FIRST:
                k,q,book=FIRST[m]
                options += [(k,q,w) for v,w in book if v==i]
            for k,q,reply in options:
                k2,q2=CAPS[n]
                yield max(k+q2,q+k2), (a,b,flip,i,reply)


def main():
    for h,target in UPPER.items():
        deadlines=[min(choices(h,x),key=lambda r:r[0])[0] for x in range(4*h)]
        if max(deadlines)>target:
            raise ValueError((h,target,deadlines))
        print(f'PASS T{h}: {4*h} openings, worst bound {max(deadlines)}',flush=True)


if __name__=='__main__':
    main()

