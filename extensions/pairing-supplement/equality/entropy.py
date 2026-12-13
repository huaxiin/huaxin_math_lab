"""Certified entropy bounds. Integer arithmetic plus exact rational intervals."""
from fractions import Fraction as F
from count import *
from itertools import product
words='0..2.13 0.1.2.3 0.31..2 02...13 02..13. 02.1..3 03..1.2 03.2.1. 031...2 031.2..'.split()
def mat(w,pr):
    h=7
    goals=[]
    for y in range(7):
        for d in [-1,0,1]:
            e=tuple(4*(y+(x if d>0 else 3-x if d<0 else 0))+x for x in range(4))
            if all(w[i//4%7]!=str(i%4) for i in e):goals.append(e)
    assert len(goals)==9
    zero=frozenset([0]) if pr else 0
    labels=[zero]
    trans={}
    for u in labels:
        t=shift(goals,u,7,pr);trans[u]=t
        labels.extend(k for k in t if k not in labels)
        assert len(labels)<1000
    return trans

def pure():
    for w in words:
        assert all(w.count(str(x))==1 for x in range(4))
        results=[]
        for proj,bound in ((True,11000),(False,26000)):
            t=mat(w,proj)
            v={u:1 for u in t}
            for k in range(1,65):
                v={u:sum(m*v[j] for j,m in t[u].items()) for u in t}
                if max(v.values())<bound**k:break
            assert max(v.values())<bound**k
            results.append((len(t),k))
        print(w,*results)
def forced_gate():
    # For each independently prescribed pair on a crossing live line,
    # test whether all remaining targets have a matching. This checks
    # the endpoint counts for every assignment of the 49 goals.
    core,_=run(1)
    def good(force,retained):
        owner={}
        def add(i,seen):
            for x in retained[i]:
                if x in force or x in seen:continue
                seen.add(x)
                if x not in owner or add(owner[x],seen):
                    owner[x]=i
                    return True
            return False
        return all(add(i,set()) and add(i,set()) for i in range(len(retained)))
    assert good(set(),core)
    out=[]
    for d in range(2):
        for k in range(1,4):
            line=[4*(4-k+i)+(3-i if d else i) for i in range(4)]
            hits=[i for i,p in enumerate(line) if L[p//4]==str(p%4)]
            if hits:
                assert len(hits)==1
                out.append(-1 if hits[0]<k else 0)
                continue
            fits=[e for e in core if set(e)<=set(line)]
            assert len(fits)==1
            e=fits[0]
            nums={sum(v//4<4 for v in pair) for pair in combinations(e,2)
                  if good(set(pair),[f for f in core if f!=e])}
            assert len(nums)==1
            out.extend(nums)
    print('forced profile before row 4',out)
    assert out==[0,0,1,0,-1,0]

def log_unit(t):
    assert 1<=t<=2
    y=(t-1)/(t+1)
    low=2*sum(y**(2*k+1)/(2*k+1) for k in range(23))
    return low,low+2*y**47/47/(1-y*y)
def logs(t):
    p=0
    while t>=2:t/=2;p+=1
    l,h=log_unit(t);a,b=log_unit(F(2))
    return l+p*a,h+p*b
def bounds():
    out=[]
    for name,cap,digits in [('W',F(9,10),377738714),('B',F(1,11000),7681826927),('T',F(1,26000),9802972711)]:
        n,d=data[name]
        def val(poly,x):
            return sum(v*x**i for i,v in enumerate(poly))
        def grad(poly,x):
            return sum(i*v*x**i for i,v in enumerate(poly))
        def sign(x):
            return grad(n,x)*val(d,x)-val(n,x)*(grad(d,x)+6*val(d,x))
        assert sum(abs(v)*cap**i for i,v in enumerate(d) if i)>0
        assert sum(abs(v)*cap**i for i,v in enumerate(d) if i)<1
        assert sign(F(0))<0<sign(cap)
        lo=F(0);hi=cap
        for _ in range(65):
            mid=(lo+hi)/2
            if sign(mid)<0:lo=mid
            else:hi=mid
        # The numerator is increasing. Enclose the denominator termwise.
        ql=sum(v*(lo if v>=0 else hi)**i for i,v in enumerate(d))
        qh=sum(v*(hi if v>=0 else lo)**i for i,v in enumerate(d))
        assert ql>0
        low=val(n,lo)/qh/hi**6
        high=val(n,hi)/ql/lo**6
        l=logs(low)[0]/76;u=logs(high)[1]/76
        assert F(digits,10**10)<l<u<F(digits+1,10**10)
        print(name,'r',format(float(lo),'.13g'),'entropy lies between',
              str(F(digits,10**10)),str(F(digits+1,10**10)))
if __name__=='__main__':
    forced_gate()
    pure()
    bounds()
    print('PASS: entropy rates for all three counts.')

