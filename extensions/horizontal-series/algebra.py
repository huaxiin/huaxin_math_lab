"""Integer and finite-field certificates for the exact recurrence degrees.
No third-party packages. Polynomial coefficients in field routines are in
ascending order. The lists Q in polynomials.json are descending (monic).
"""
import json
import math
from pathlib import Path
from struct import Struct
from outer import alphabet,build,lump,terms
ROOT=Path(__file__).resolve().parent

CASES={
    # largest length: (raw states, quotient, extra zero roots, degree,
    #                 {prime: degrees of the monic irreducible factors})
    12:(30,16,2,11,{19:[2,2,7],23:[1,10]}),
    13:(242,80,2,37,{29:[2,2,14,19],23:[5,32]}),
    14:(252,117,1,83,{103:[1,1,2,8,71],31:[7,16,60]}),
    15:(1539,399,0,399,{19:[1,14,53,331],11:[3,33,39,104,220]}),
    16:(1539,399,0,399,{41:[1,2,2,2,3,5,38,39,307],149:[21,123,255]}),
    17:(1539,399,0,399,{47:[1,4,123,271],43:[2,45,133,219]}),
    18:(1539,399,0,399,{113:[1,1,1,1,2,4,82,307],127:[15,33,149,202]})
}

def normalize(a):
    while a and a[-1]==0:a.pop()
    return a

def gcd_degree(a,b,p):
    a,b=normalize(a[:]),normalize(b[:])
    while b:
        inv=pow(b[-1],-1,p)
        while len(a)>=len(b):
            c=a[-1]*inv%p
            delta=len(a)-len(b)
            for j,v in enumerate(b):
                a[delta+j]=(a[delta+j]-c*v)%p
            normalize(a)
        a,b=b,a
    return len(a)-1

def frob(f,p):
    """Return x^(p^t) mod f, for t=1,2,... via the F_p-linear map.

    Integers encode coefficient vectors in base 2^32.  No carries are
    possible by the bounds below.  Advancing p shifts between
    normalizations gives the jth column x^(jp). The matrix-vector product
    uses all normalized columns and is then reduced once per coefficient.
    """
    n=len(f)-1
    assert n>=2 and f[-1]==1 and max(p*(p-1)**2+p,n*(p-1)**2)<2**32
    words=Struct('<'+str(n)+'I')
    def pack(v):
        return int.from_bytes(words.pack(*v),'little')
    def unpack(z):
        return [t%p for t in words.unpack(z.to_bytes(4*n,'little'))]
    shift=32*(n-1)
    mask=(1<<shift)-1
    neg=pack([(-x)%p for x in f[:-1]])
    columns=[1]
    for _ in range(1,n):
        z=columns[-1]
        for k in range(p):
            top=(z>>shift)%p
            z=((z&mask)<<32)+top*neg
        columns.append(pack(unpack(z)))
    v=[0,1]+[0]*(n-2)
    while True:
        v=unpack(sum(b*c for b,c in zip(v,columns)))
        yield v

def prime(x):
    return x>=2 and all(x%j for j in range(2,math.isqrt(x)+1))

def profile(q,p,degs):
    assert prime(p) and sum(degs)==len(q)-1 and min(degs)>0
    f=[c%p for c in reversed(q)]
    needed={t for d in degs for t in range(1,d+1) if d%t==0}
    for t,v in enumerate(frob(f,p),1):
        if t in needed:
            g=v[:]
            g[1]=(g[1]-1)%p
            assert gcd_degree(f,g,p)==sum(i for i in degs if t%i==0)
        if t==max(degs):break
    # The computed degrees count each distinct irreducible factor once.
    # Inversion over divisors and sum(degs)==deg f certify squarefreeness.
    possible=1
    for d in degs:
        possible|=possible<<d
    return possible

def verify(limit,q):
    n,N,z,d,profiles=CASES[limit]
    assert len(q)==d+1 and q[0]==1 and q[1]!=0 and q[-1]!=0
    assert all(type(c) is int for c in q) and d>2 and d%2==1
    gs=alphabet(8,limit)
    M=build(gs)[1]
    A=lump(M)
    assert len(M)==n and len(A)==N
    def advance(v,c=0):
        return [c+sum(v[j]*w for j,w in row.items()) for row in A]
    v=[1]*N
    for c in q[1:]:
        v=advance(v,c)
    for i in range(z):
        if i==z-1:assert v[0]!=0
        v=advance(v)
    assert not any(v)
    choices=(1<<(d+1))-1
    for p,ds in profiles.items():
        choices&=profile(q,p,ds)
    assert choices==1+(1<<d)
    assert any(d<2*j<2*d and prime(j) for ds in profiles.values() for j in ds)
    free=sum(max(0,limit-15-l) for l in range(4))
    start=[t<<(free*i) for i,t in enumerate(terms(A,5))]
    print('PASS',limit,'positions',len(gs),'+',free,'states',n,N,'tail',z,
          'degree',d,'two rows',math.comb(d+1,2),'four rows',math.comb(d+3,4),flush=True)
    print('digits',max(len(str(v)) for v in q),'initial terms',start,flush=True)
    return start

def main():
    if not __debug__: raise RuntimeError('Enable assertions')
    obj=json.loads((ROOT/'polynomials.json').read_text(encoding='utf8'))
    for limit in CASES:
        verify(limit,obj[str(limit)])
    for L in range(8,12):
        M=lump(build(alphabet(8,L))[1])
        assert len(M)==2
        v=list(terms(M,15))
        a=2**math.comb(L-6,2)-1
        assert v[:2]==[1,1+a] and all(v[t+2]==v[t+1]+a*v[t] for t in range(13))
        print('PASS',L,'two-state recurrence',a,v[:5])

if __name__=='__main__':main()

