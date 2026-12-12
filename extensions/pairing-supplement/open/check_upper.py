"""Verify explicit protective pairings, their insertions, and the OGF.
Only Python's standard library is required.  Coordinates start at zero.
Run check_lower.cpp as well for the lower bounds.
"""
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Assertions required: run without -O or -OO.')

ROOT = Path(__file__).resolve().parent
UP = {14,20,22,35,56,77,98}
DOWN = {11,45,60,66}
SPECIAL = {5,41,43,60,62}


def earliest(h):
    if h < 7:
        return 0
    return (10*h - 50 + 18)//19 + int(h%76 in SPECIAL) + int(h in UP) - int(h in DOWN)


def g(m):
    assert m >= 0
    return 12-m if m<5 else (12,11,10,12)[m%4]


def lower_pass(h, t):
    """Necessary tests proved in the note and in check_lower.cpp."""
    if t<0 or 3*t < h-6+4*(h//7):
        return False
    if h>=13 and h%7==6 and 3*t < h-6+4*(h//7)+3:
        return False
    if h<19:
        return True
    m = 2*t-h+6
    if m<0 or 19*t-10*h+60<g(m):
        return False
    return True


def read_rows(word):
    if word=='-':
        return []
    assert len(word)%5==0
    return [tuple(int(x,16) for x in word[i:i+5]) for i in range(0,len(word),5)]


def witness(rows, rounds):
    """Decode the rows into concrete White cells and disjoint pairs."""
    h=len(rows)
    white={(x,y) for y,(w,*_) in enumerate(rows) for x in range(4) if (w>>x)&1}
    assert len(white)==rounds
    pairs=[]
    for x in range(4):
        marks=[y for y,r in enumerate(rows) if (r[1]>>x)&1]
        assert len(marks)%2==0
        for a,b in zip(marks[::2],marks[1::2]):
            assert 1<=b-a<=6
            pairs.append(((x,a),(x,b)))
    for y,(_,__,flat,rise,fall) in enumerate(rows):
        for mask,dy in ((flat,0),(rise,1),(fall,-1)):
            if not mask:
                continue
            assert mask.bit_count()==2 and (not dy or y>=3)
            pairs.append(tuple((x,y+(x-3)*dy if dy>=0 else y-x)
                               for x in range(4) if (mask>>x)&1))
    mate={}
    for a,b in pairs:
        assert a!=b and a not in mate and b not in mate
        mate[a]=b
        mate[b]=a
    assert white.isdisjoint(mate)
    empty={(x,y) for x in range(4) for y in range(h)}
    assert set(mate)<=empty
    assert len(empty-white-set(mate))>=rounds

    # Generate every target directly, independently of the encoding.
    goals=0
    for x0,y0,dx,dy,size in (
        [(0,y,1,0,4) for y in range(h)]
        + [(0,y,1,1,4) for y in range(h-3)]
        + [(0,y+3,1,-1,4) for y in range(h-3)]
        + [(x,y,0,1,7) for y in range(h-6) for x in range(4)]
    ):
        line={(x0+j*dx,y0+j*dy) for j in range(size)}
        assert white & line or any(mate.get(p) in line for p in line), (h,line)
        goals+=1
    return len(pairs),goals


def check_pairings():
    certs=(ROOT/'pairings.txt').read_text(encoding='ascii').splitlines()
    assert len(certs)==174
    goals=0
    for h,line in enumerate(certs,1):
        n,t,l,c,r=line.split()
        assert int(n)==h and int(t)==earliest(h)
        l,c,r=map(read_rows,(l,c,r))
        assert len(l)+len(r)==h and len(c)==76*(h>=99)
        for block in (l,c,r):
            for x in range(4):
                assert sum((p[1]>>x)&1 for p in block)%2==0
        p,g0=witness(l+r,int(t))
        goals+=g0
        if c:
            assert len(l)>=3
            assert sum(row[0].bit_count() for row in c)==40
            for copies in (1,2):
                t1=earliest(h+76*copies)
                assert t1==int(t)+40*copies
                p1,g1=witness(l+c*copies+r,t1)
                assert p1==p+112*copies
                goals+=g1
    print('Upper bounds: 174 bases, 76 repeatable blocks, 326 boards,',goals,'targets.')


def gcd_mod(a,b,q):
    def trim(f):
        while f and not f[-1]:
            f.pop()
        return f
    a=trim([x%q for x in a])
    b=trim([x%q for x in b])
    while b:
        while len(a)>=len(b):
            k=len(a)-len(b)
            c=a[-1]*pow(b[-1],-1,q)%q
            for i,x in enumerate(b):
                a[k+i]=(a[k+i]-c*x)%q
            trim(a)
        a,b=b,a
    return len(a)-1


def check_formula():
    # At h>=99, m>=5 for every possible solution by S>=8.
    # Increasing h by 76, t by 40 preserves S and increases m by 4.
    for h in range(1,175):
        t=earliest(h)
        assert lower_pass(h,t), (h,t)
        assert all(not lower_pass(h,s) for s in range(t)), (h,t)
        if h>=99:
            assert 2*(t-1)-h+6>=5 or 19*(t-1)-10*h+60<8
            assert 19*(t-1)-10*h+60<g(2*(t-1)-h+6)
            assert earliest(h+76)==t+40
    assert earliest(98)==50 and earliest(174)==89
    N=[earliest(i)-earliest(i-1)-earliest(i-76)+earliest(i-77) for i in range(176)]
    D=[1,-1]+[0]*74+[-1,1]
    assert N[-1]==1 and len(D)==78
    assert sum(N)==40
    prime=next(q for q in (2,3,5,7,11,13,17,19,23,29,31) if gcd_mod(N,D,q)==0)
    print('Reduced OGF: degree 175 numerator, denominator (1-z)(1-z^76).')
    print('Coprimality certified modulo',prime)
    print('e(27) =',earliest(27),'; e(98) =',earliest(98),'; e(174) =',earliest(174))
    return N


if __name__=='__main__':
    check_pairings()
    N=check_formula()
    if '--numerator' in sys.argv:
        print('Numerator coefficients in ascending order:',N)

