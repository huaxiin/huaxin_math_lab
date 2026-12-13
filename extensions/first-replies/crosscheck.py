"""Independent audit of the row charges. Normalise z instead of a. Work
    with intervals of origins, not with lists of seven-cell windows."""
from itertools import product, permutations, combinations
from collections import Counter
from functools import lru_cache
if not __debug__:raise RuntimeError('Use Python without -O.')
from colours import TARIFFS,BUDGET,CASES
def proof(h):
    C,H,V,D=TARIFFS[h];extra=BUDGET[h]
    cnt=[0]*4; ex=[10000]*4
    @lru_cache(None)
    def axis(a,b):
        x,y=a;u,v=b
        return 0 if y==v else 1 if x==u else 2 if y-x==v-u else 3 if y+x==v+u else 4
    def walk(o,d,t):
        x,y=o
        return [(x+t,y),(x,y+t),(x+t,y+t),(x-t,y+t)][d]
    @lru_cache(None)
    def make(row):
        z=(0,row)
        return tuple(tuple(walk(z,d,i) for i in range(-6,7) if i!=0 and 0<=walk(z,d,i)[1]<h)for d in range(4))
    @lru_cache(None)
    def seg(g):
        p=g[0]
        d=axis(p,g[1])
        if d==4 or any(axis(p,q)!=d for q in g[2:]):return None
        x,y=p
        key=(d,(y,x,x-y,x+y)[d])
        t=sorted((q[0]if not d else q[1])for q in g)
        lo=t[-1]-6;hi=t[0]
        if d:lo=max(0,lo);hi=min(h-7,hi)
        if lo>hi:return None
        return key,lo,hi
    def price(group,base):
        assert len(set(group))==len(group)
        amount=0
        for j,((d,s),lo,hi)in enumerate(base):
            fee=lambda t:H[s] if d==0 else V[t] if d==1 else D[t]
            for t in range(lo,hi+1):
                if not any((d,s)==i and a<=t<=b for i,a,b in base[:j]):amount+=fee(t)
        return amount
    def test(i,group,base):
        cnt[i]+=1
        gap=sum(C[y]for x,y in group)+(extra*len(group)if i in [1,2] else 0)-price(group,base)
        assert gap>=0,(i,group,gap)
        ex[i]=min(gap,ex[i])
    for y in range(h):
        z=(0,y)
        rays=make(y)
        for sites in rays:
            for x in sites:
                test(0,(x,z),[seg((x,z))])
        for r,s in permutations(range(4),2):
            for a,b in product(rays[r],rays[s]):
                abr=seg((a,b))
                if not abr:continue
                for u in rays[r]:
                    if a==u:continue
                    L=seg((a,u,z))
                    if not L: continue
                    for v in rays[s]:
                        if v==b:continue
                        R=seg((b,v,z))
                        if not R:continue
                        G=(a,b,z,u,v)
                        base=[abr,L,R]
                        test(1,G,base)
                        choices={}
                        for p,q in [(u,v),(a,v),(b,u),(z,u),(z,v)]:
                            d=axis(p,q)
                            if d==4:continue
                            for step in range(-6,7):
                                w=walk(p,d,step)
                                if w in G or not 0<=w[1]<h:continue
                                e=seg((p,q,w))
                                if e:choices.setdefault(w,[]).append(e)
                        for w,ss in choices.items():test(2,G+(w,),base+ss)
        for a,b in permutations([t for t in range(-6,7)if t],2):
            if a==-b or (a+b)%2:continue
            g=((0,y),(a,y),(b,y),(0,y-a),(0,y+b),((a+b)//2,y+(b-a)//2))
            if not all(0<=r<h for x,r in g):continue
            T=[seg(tuple(g[i]for i in I))for I in [(0,1,2),(0,3,4),(1,3,5),(2,4,5)]]
            if None not in T:test(3,g,T)
    assert tuple(cnt)==CASES[h]
    assert tuple(ex)=={7:(0,65,0,0),8:(0,12,0,0),9:(0,9,0,2)}[h]
    print('PASS independent count',h,cnt,ex,flush=True)
for h in (7,8,9):proof(h)

