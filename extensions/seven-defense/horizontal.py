"""Exact transfer calculation for aligned horizontal additions."""
from fractions import Fraction


def histogram(length,weights):
    # Uncommitted, forced 0, forced 1 for the next potential pair p_i.
    a,b=weights
    s,t,u=1,0,0
    out=[]
    for _ in range(length):
        out.append(s+t+u)
        s,t,u=(1+b)*s+t,a*(1+b)*s+(1+a)*(1+b)*u,b*t
    return out


def polynomial(k):
    return (1,-(k+1),-k*(k+1)*(k+2),k*(k+1)**3)


def conv(a,b,j):
    return sum(x*b[j-t] for t,x in enumerate(a) if 0<=j-t<len(b))


def rankdet(m,mod):
    a=[[x%mod for x in row] for row in m]
    d=1
    for i in range(len(a)):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:return 0
        if i!=j:
            a[i],a[j]=a[j],a[i]
            d=-d
        d=d*a[i][i]%mod
        inv=pow(a[i][i],-1,mod)
        for j in range(i+1,len(a)):
            c=a[j][i]*inv%mod
            for t in range(i,len(a)):
                a[j][t]=(a[j][t]-c*a[i][t])%mod
    return d


def solve(rows):
    a=[list(map(Fraction,r)) for r in rows]
    for i in range(len(rows)):
        j=next(k for k in range(i,len(rows)) if a[k][i])
        a[j],a[i]=a[i],a[j]
        a[i]=[x/a[i][i] for x in a[i]]
        for j in range(len(rows)):
            if j!=i:
                c=a[j][i]
                a[j]=[x-c*y for x,y in zip(a[j],a[i])]
    assert all(row[-1].denominator==1 for row in a)
    return [int(row[-1]) for row in a]


def test_four(k):
    terms=histogram(80,(k,k))
    denom=polynomial(k)
    w=k*(k+1)
    assert [conv(denom,terms,i) for i in range(80)]==[1,w,-w]+[0]*77
    z=[v**4 for v in terms]
    hankel=[z[i:i+15] for i in range(15)]
    det=rankdet(hankel,1000003)
    assert det
    # An order-15 recurrence follows from degree-four homogeneous
    # polynomials in 3 variables. Determine its coefficients exactly.
    d=[1]+solve([list(reversed(z[i:i+15]))+[-z[i+15]] for i in range(15)])
    assert all(not conv(d,z,i) for i in range(15,len(z)))
    print('k',k,'single row',terms[:5],'Hankel determinant mod 1000003',det)
    print('four rows, numerator', [conv(d,z,i) for i in range(15)])
    print('four rows, denominator', d)


def brute(n):
    # An independent count; no transfer states. Here each length class
    # has exactly one possible goal per starting point.
    covers=set()
    for p in range(1<<(n+1)):
        if p&(p<<1):continue
        A=p&((1<<n)-1)
        B=(p|(p>>1))&((1<<n)-1)
        choice=A|(B<<n)
        t=choice
        while True:
            covers.add(t)
            if not t:break
            t=(t-1)&choice
    for k in (1,15):
        answer=sum(k**r.bit_count() for r in covers)
        assert answer==histogram(n+1,(k,k))[-1]
    return len(covers)


def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    print('explicit union of paired families', [brute(n) for n in range(9)])
    for k in (1,15):
        test_four(k)


if __name__=='__main__':
    main()
