"""Direct window counts for rigidity.md, without plane.py or its goal generator."""
from bisect import bisect_right
from random import Random
from collections import defaultdict
from functools import lru_cache
def require(x):
    if not x:raise AssertionError('wrong geometry')
def trial(H,L,random):
    H=int(H)
    W=len(L)
    L=[sorted(v)for v in L]
    cuts=[(i,b)for i,bs in enumerate(L)for b in bs]
    def span(i,b):
        return min((c-b)%H or H for c in L[i])
    require(all(span(i,b)>=7 for i,b in cuts))
    def vert():return tuple(random.randint(2,7)for x in range(4))
    low={(i,b):vert()for i,b in cuts}
    high={(i,b):vert()for i,b in cuts}
    @lru_cache(None)
    def tile(x,y):
        i,u=divmod(x,4);bs=L[i%W];j,v=divmod(y,H)
        ix=bisect_right(bs,v)-1
        b=bs[ix]+(j-int(ix<0))*H
        h=span(i%W,b%H)
        require(0<=y-b<h)
        return (i,b),h,u,y-b
    def has_goal(d,k,h,S):
        if d==0:return len(S)>=4
        if d==1:
            u=S[0][0]
            i=k[0]%W;b=k[1]%H
            return (len(S)>=7 or (S[0][1]==0 and len(S)>=low[i,b][u])
                   or (S[-1][1]==h-1 and len(S)>=high[i,(b+h)%H][u]))
        if len(S)>=4:return True
        if len(S)<3:return False
        return list(S) in ([(1,0),(2,1),(3,2)],[(0,2),(1,1),(2,0)],
                      [(1,h-1),(2,h-2),(3,h-3)],[(0,h-3),(1,h-2),(2,h-1)])
    tally=defaultdict(int)
    for x in range(4*W):
        for y in range(H):
            for d,(dx,dy) in enumerate(((1,0),(0,1),(1,1),(1,-1))):
                S=defaultdict(list)
                for t in range(7):
                    k,h,u,r=tile(x+t*dx,y+t*dy)
                    S[k,h].append((u,r))
                if any(has_goal(d,k,h,s)for (k,h),s in S.items()):continue
                require(d!=0)
                if d==1:
                    require(len(S)==2)
                    i,b=max(k for k,h in S)
                    tally[i%W,b%H,1]+=1
                else:
                    i=(x+3)//4
                    c=[(k,s)for (k,h),s in S.items()if k[0]==i]
                    require(len(c)==2 and all(len(s)==2 for k,s in c))
                    b=max(k[1]for k,s in c)
                    tally[i%W,b%H,2]+=1
    total=0
    for i,b in cuts:
        miss=sum((b+a)%H not in L[(i+j)%W]for a in (-5,5)for j in (-1,1))
        require(tally[i,b,2]==4+miss)
        require(tally[i,b,1]==sum(max(0,u+v-8)for u,v in zip(high[i,b],low[i,b])))
        total+=4+miss
    require(total>=6*len(cuts)-2*sum(span(i,b)==10 for i,b in cuts))
    return total
def main():
    random=Random(7157984)
    c=0
    for h in range(7,23):
        for j in range(h):
            x=trial(h,[[0],[j]],random)
            require((x==8)==(j==5 and h==10))
            if h!=10 and j==5:require(x==12)
            c+=1
    print('PASS',c,'homogeneous two-strip periods')
    for t in range(80):
        H=random.randint(26,59);W=random.randint(1,5)
        def partition():
            n=random.randint(2,H//7)
            origin=random.randrange(H);z=origin
            out=[]
            for i in range(n):
                out.append(z%H)
                z+=random.randint(7,origin+H-(n-i-1)*7-z)
            return out
        trial(H,[partition() for i in range(W)],random)
    print('PASS 80 periodic tests with mixed heights')
    require(trial(30,[[0,10,20],[5,15,25]],random)==24)
    print('PASS 10 rows, offset 5')
if __name__=='__main__':main()
