"""Exact arithmetic and finite geometric checks for the vector-strategy note.
No matrix estimates are inferred from tests. Python 3.9+, no dependencies.
"""
from itertools import combinations, product
from fractions import Fraction as F

DIR = ((1,0), (0,1), (1,1), (1,-1))
START = (
    ((0,0),(0,1),(1,2),(1,3),(2,4),(2,5),(3,6),(3,7)),
    ((0,2),(1,4),(2,0),(3,0),(4,0),(5,1),(6,2),(7,1)),
    ((1,6),(3,2),(3,3),(4,2),(5,0),(5,6),(5,7),(7,3)),
    ((1,7),(4,5),(5,5),(6,5),(6,6),(7,0),(7,6),(7,7)),
)

def check_nine():
    ends = set()
    cells = set(product(range(8),repeat=2))
    n = 0
    for (dx,dy), roots in zip(DIR, START):
        assert len(roots)==8
        assert {(dy*x-dx*y)%8 for x,y in roots} == set(range(8))
        for x,y in roots:
            for t in (0,1):
                p = ((x+t*dx)%8, (y+t*dy)%8)
                assert p not in ends
                ends.add(p)
        for x,y in cells:
            starts = [t for t in range(8)
                      if ((x+t*dx)%8,(y+t*dy)%8) in roots]
            assert len(starts)==1
            n+=1
    assert ends==cells and n==256
    print('k=9: 64 endpoints and',n,'window types checked (ordinary lattice lifts).')

def check_four():
    cases = []
    for a,b in product(range(-2,3),repeat=2):
        if len({0,-a,b})!=3 or len({0,a,b})!=3: continue
        if max(0,-a,b)-min(0,-a,b)>2: continue
        if max(0,a,b)-min(0,a,b)>2: continue
        if (b-a)%2==0: cases.append((a,b))
    assert not cases
    print('H,V and both diagonals: no four triples with six distinct pairwise intersections.')

def check_constants():
    for k,L,c,e,bound in ((7,46,F(3),F(1,2),F(13,4)),
                          (8,670,F(15,4),F(3,8),F(63,16))):
        for t in range(2,k+1):
            assert k-t+1 <= c*F(t,t-1) + (e if t==3 else 0)
        # m >= m0: prove k + 1 + 1/m0 - 2*sqrt(k+1/m0) < c.
        m0 = 3 if k==7 else 2
        z = k+F(1,m0)
        assert (z+1-c)**2 < 4*z
        if m0==3:
            for t in range(4,2*k):
                assert 2*k-t+1 <= c*F(2*t,t-2)
        assert c+e/2==bound
        def windows(n): return 2*(n-k+1)*(2*n-k+1)
        assert windows(L) > bound*L**2
        assert all(windows(l)<=bound*l*l for l in range(k,L))
        print('k=%d: L=%d, windows=%d > %s, asymptotic fraction <= %s'
              %(k,L,windows(L),bound*L**2,bound/4))

if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Use normal Python without -O.')
    check_nine()
    check_four()
    check_constants()
