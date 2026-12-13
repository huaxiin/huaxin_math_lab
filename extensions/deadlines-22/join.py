"""Recheck all openings, both geometries and the disjoint-block clock arithmetic.
The clocks for heights 7–11 are checked by check.py. The additional bounds
use the four-empty-cell lemma and the C14 defense from strip28.
"""
from functools import lru_cache

CAPS = {7:(6,11), 8:(9,13), 9:(10,15), 10:(12,18), 11:(20,22)}
FIRST = {
    8: (8,13,[(0,1),(1,4),(4,1),(5,1),(8,4),(9,1),(12,4),(13,1),
              (16,4),(17,1),(20,4),(21,1),(24,4),(25,1),(28,4),(29,1)]),
    9: (9,14,[(0,1),(2,1)])}
UPPER = {14:17, 15:19, 16:21, 17:23, 18:25, 19:28, 20:30, 21:38, 22:42}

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


def choices(h, opening, caps=CAPS):
    for a in caps:
        b=h-a
        if b not in caps:
            continue
        for flip in (False,True):
            upper,i=geometry(h,a,flip)[opening]
            m,n=(b,a) if upper else (a,b)
            options=[(*caps[m],None)]
            if m in FIRST:
                k,q,book=FIRST[m]
                options += [(k,q,w) for v,w in book if v==i]
            for k,q,reply in options:
                k2,q2=caps[n]
                yield max(k+q2,q+k2), (a,b,flip,i,reply)


def check_joins(caps, bounds):
    for height, target in bounds.items():
        deadlines = [min(value for value, _ in choices(height, cell, caps))
                     for cell in range(4 * height)]
        if max(deadlines) != target:
            raise ValueError((height, target, deadlines))
        print(f'PASS T{height}: {len(deadlines)} openings, worst bound {target}', flush=True)


def main():
    check_joins(CAPS, UPPER)
    # No extra timing assumptions on C12 to C14. Restrict the C14 strategy
    # to the rows next to the seam, then apply the four-empty-cell lemma.
    taller = {h: (2*h - 2, 2*h) for h in range(12, 15)}
    print('Adding the C14 defense and its restrictions:', flush=True)
    check_joins(CAPS | taller, {21: 37, 22: 39, 23: 41, 24: 44,
                                25: 48, 26: 50, 27: 52, 28: 54})


if __name__ == '__main__':
    main()
