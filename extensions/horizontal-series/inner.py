"""Inner-row transfer, rational function and independent restricted-interval tests."""
from itertools import product
from math import isqrt,comb
from random import Random
from outer import build,lump,alphabet,terms
from direct import cells,all_pairs
from algebra import prime,CASES

def size(L):
    g=alphabet(8,min(L,18))
    m=sum(t==2 for t,l,c in g)
    a=1<<m
    b=1<<sum(t==2 and l!=0 for t,l,c in g)
    c=1<<sum(t==3 and l==0 for t,l,c in g)
    free=sum(max(0,L-15-l) for l in range(4))
    factor=1<<(len(g)-m-c.bit_length()+1+free)
    return a,b,c,factor

def matrix(a,b,c):
    return [[c,(a-1)*c,0,0],
            [1,b-1,c-1,(b-1)*(c-1)],
            [0,a*c,0,0],
            [0,b,0,b*(c-1)]]

def fractions(a,b,c):
    # z should subsequently be replaced by factor*z.
    p=[1,(a-b)*c,-b*c*(c-1)]
    q=[1,-b*c,b*c-a*c*c,a*b*c*c*(c-1)]
    return p,q

def multiply(r,s):
    return [sum(r[j]*s[j][k] for j in range(4)) for k in range(4)]

def check_identity(a,b,c):
    M=matrix(a,b,c)
    v=[1,0,0,0]
    p,q=fractions(a,b,c)
    seq=[]
    for i in range(12):
        seq.append(sum(v))
        v=multiply(v,M)
    # Four consecutive zeros in the proper tail suffice by Cayley-Hamilton.
    assert [sum(seq[n-j]*w for j,w in enumerate(q) if n>=j) for n in range(len(seq))]==p+[0]*(len(seq)-len(p))
    return seq

def universal(items):
    # Consider every consecutive run of indices. A target is retained
    # iff all full blocks lie inside. The only representative is x=3.
    n=max(i+m for i,m,l,c in items)
    for a in range(n):
        for b in range(a+1,n+1):
            allowed=-1
            hit=all_pairs(b-a)
            for i,m,l,c in items:
                if a<=i and i+m<=b:
                    u,v=cells(i,m,l,c)
                    selected=sum(1<<(r-a) for r in range(a,b) if u<=4*r+3<=v)
                    allowed&=hit[selected]
                    if allowed==0:return False
    return True

def accepted(items):
    f=g=False
    for i in range(max(t for t,m,l,c in items)+1):
        local=[(m,l) for t,m,l,c in items if t==i]
        if f and (2,0) in local:return False
        f,g=g or any(m==2 for m,l in local),f and (3,0) in local
    return True

def check_moves():
    rs=alphabet(8,18)
    A=rs[:16]
    B=rs[16:]
    rng=Random(404)
    count=0
    for g,h,t in product(A,B,A):
        items=[(0,*g),(1,*h),(3,*t)]
        assert universal(items)==accepted(items)
        count+=1
    for n in range(1,9):
        for _ in range(500):
            items=[(rng.randrange(n),*rng.choice(rs)) for j in range(rng.randint(1,12))]
            assert universal(items)==accepted(items),items
            count+=1
    print('PASS inner-run tests',count,flush=True)

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    check_moves()
    for L in range(8,19):
        a,b,c,h=size(L)
        v=check_identity(a,b,c)
        p,q=fractions(a,b,c)
        assert p[0]==1 and q[0]==1
        if L>=12:
            m={12:7,13:11,14:11}.get(L,7)
            assert prime(m) and all(sum(u*x**(3-j) for j,u in enumerate(q))%m for x in range(m))
            d=CASES[L][3]
            r=comb(d+1,2)*6
        else:
            A=4*a-3
            B=b*b+4*(a-b)
            assert A>1 and B>1 and isqrt(A)**2!=A and isqrt(B)**2!=B
            assert (isqrt(A*B)**2==A*B)==(L==8)
            r=5 if L==8 else 9
        print('PASS',L,'parameters',a,b,c,h,'denominator',q,
              'four-row degree',r,'inner',[x*h**j for j,x in enumerate(v[:4])],flush=True)
    from outer import step,letter,start
    # Ordinary horizontal thresholds under the internal tasks.
    # Two consecutive 14s on an outer row lose, as do consecutive 11s
    # on an inner row. At 15 and 12 respectively, a periodic test closes.
    bad14=letter([(2,3,3)])
    assert step(step(start,bad14),bad14) is None
    assert not accepted([(0,2,0,3),(1,2,0,3)])
    state=start
    symbol=letter(alphabet(15,18))
    seen=set()
    while state not in seen:
        assert state is not None
        seen.add(state)
        state=step(state,symbol)
    assert not any(m==2 and l==0 for m,l,c in alphabet(12,18))
    print('PASS sharp thresholds 15 and 12')

if __name__=='__main__':main()

