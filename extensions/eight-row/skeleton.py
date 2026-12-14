"""Horizontal pairs plus six-site transverse switches on the six interior rows.

The three transverse lines of each piece are distinct in direction.
Only the optional exact() routine reduces coordinates modulo six.
The pieces() generator uses integer coordinates throughout.
"""
from itertools import permutations
from collections import Counter

V=(0,1,-1)
Y=range(1,7)
def through(p,s):
    x,y=p
    return s,x-y*s
def at(line,y):
    s,c=line
    return (c+s*y,y)
def meet(g,h):
    s,x=g
    t,z=h
    if (z-x)%(s-t): return None
    y=(z-x)//(s-t)
    if y in Y:return at(g,y)

def pieces(i,y):
    """Yield kind, fixed sites, transverse lines, private positions."""
    for a,b in [((i,y),(i+1,y)),((i+1,y),(i,y))]:
        for s,t,r in permutations(V):
            B,C=through(a,s),through(b,t)
            z=meet(B,C)
            if z is None:continue
            D=through(a,r)
            v=meet(C,D)
            if v is not None:
                yield 'f',(a,b,z,v),(B,C,D),(B,D)
            # t is symmetric in (a,b); use the increasing order.
            if a>b:continue
            for j in Y:
                u=at(B,j)
                if u in (a,z):continue
                D=through(u,r)
                v=meet(C,D)
                if v is None or v in (a,b,z,u):continue
                yield 't',(a,b,z,u,v),(B,C,D),(D,)

def match(lists):
    chosen={}
    def extend(i,seen):
        for p in lists[i]:
            if p in seen:continue
            seen.add(p)
            if p not in chosen or extend(chosen[p],seen):
                chosen[p]=i
                return True
        return False
    return all(extend(i,set()) for i in range(len(lists)))

def exact():
    def bit(p):
        x,y=p
        return 1<<(6*(y-1)+x%6)
    def index(d):
        s,c=d
        return 1<<(6*V.index(s)+c%6)
    data={}
    for y in Y:
        pool={}
        for i in (range(1) if y==1 else range(6)):
            for kind,p,g,l in pieces(i,y):
                cells=sum(map(bit,p))
                if cells.bit_count()!=len(p):continue
                slots=tuple(sorted(sum(bit(at(h,j))for j in Y)for h in l))
                pool[(cells,sum(map(index,g)),slots)]=(kind,p,g)
        data[y]=pool
    print('Candidates by row after fixing the first pair',list(map(len,data.values())))
    depths=Counter()
    feasible=Counter()
    order=sorted(data,key=lambda y:len(data[y]))
    def rec(k,used,goals,slots):
        depths[k]+=1
        if k==6:
            if match([[i for i in range(36) if (s&~used)>>i&1] for s in slots]):feasible['match']+=1
            return
        for cells,t,ls in data[order[k]]:
            if used&cells or goals&t:continue
            rec(k+1,used|cells,goals|t,slots+ls)
    rec(0,0,0,())
    print('Rows',order,'prefixes',sorted(depths.items()),'complete',depths[6],'with matching',feasible['match'])
    return depths[6],feasible['match']

if __name__=='__main__':
    print('Raw candidates',[(y,dict(Counter(k for k,*_ in pieces(0,y)))) for y in Y])
    exact()
