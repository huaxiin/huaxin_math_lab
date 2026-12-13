"""Plane counting at both ends of the colour budget. No external dependencies."""
from itertools import product
from fractions import Fraction as F
from check import START,GOALS
from eight import UNITS,assignment

D=((1,0),(0,1),(1,1),(1,-1))

def paired(k):
    seen=0
    for x,y,d in product(range(8),range(8),range(4)):
        t=(y,x,y-x,y+x)[d]%8
        u=x if d!=1 else y
        seen+=any((u+j)%8==START[d][t]for j in range(k-1))
    return F(seen,256)

def six(k):
    lookup=assignment()
    seen=0
    for x,y,d in product(range(6),range(6),range(4)):
        dx,dy=D[d]
        parts={}
        for j in range(k):
            r,s=x+j*dx,y+j*dy
            n,a,u,v=lookup[r%6,s%6]
            parts.setdefault((n,r-u,s-v),set()).add(a)
        seen+=any(set(T)<=cells for (n,_,_),cells in parts.items()for T in GOALS[UNITS[n][0]])
    return F(seen,144)

def geometry():
    for a,b in product(range(-8,9),repeat=2):
        if a*b==0 or abs(a)==abs(b) or (a+b)%2:continue
        # The diagonal through (a,0) has slope +1 and intercept -a.
        m=(a+b)//2
        def span(*z):return max(*z)-min(*z)
        d=[span(0,a,b),span(0,-a,b),span(0,a,m),span(0,b,m)]
        assert min(d[:2])>=3 and sum(d[:2])>=7 and min(d[2:])>=2 and sum(d)>=11
    print('PASS four crossing triples, planar geometry.')

def bounds():
    for k in range(2,10):
        p=paired(k)
        q=six(k)
        assert p==min(1,F(k-1,8))
        assert q==(F(4*k-7,24) if k<=7 else 1)
        if k<=8:
            for n,g in [(5,3*k-5),(6,4*k-7)]:
                assert 6*g<=3*(k-1)*n+max(0,k-4)*n
            assert 4*k-11<=3*(k-1)
        if k<=7:
            assert max(p,q)==F(k-1,8)+F(max(0,k-4),24)
        print('PASS k =',k,'fixed-pair coverage',p,'six-site coverage',q)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use -O')
    geometry()
    bounds()

