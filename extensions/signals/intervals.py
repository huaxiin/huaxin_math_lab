"""Small independent comparison of minimax and the interval formula.
Run python -B intervals.py. Only the standard library is used.
"""
from functools import cache
from itertools import combinations

def minimal(family):
    g=[]
    for i in sorted(set(family),key=int.bit_count):
        if not any(i & j==j for j in g):
            g.append(i)
    return tuple(sorted(g))

@cache
def turns(f):
    if not f:return 999
    if not f[0]:return 0
    u=0
    for g in f:u|=g
    points=[1<<i for i in range(u.bit_length()) if (u>>i)&1]
    def black(p):
        taken=minimal(g&~p for g in f)
        if 0 in taken:return 1
        return min(999,1+max(turns(minimal(g for g in taken if not g&q)) for q in points if q!=p))
    return min(black(p) for p in points)

def chain(f):
    if 0 in f:return 0
    if any(g.bit_count()==1 for g in f):return 1
    best=999
    for g in f:
        if g.bit_count()!=2:continue
        i=g.bit_length()-1
        m=2
        while True:
            if 3<<i in f:
                best=min(best,m)
                break
            if 7<<i not in f:break
            i+=2
            m+=1
    return best

def antichains(n):
    for m in range(n+1):
        for L in combinations(range(n),m):
            for R in combinations(range(n),m):
                if all(a<=b for a,b in zip(L,R)):
                    yield tuple((2<<b)-(1<<a) for a,b in zip(L,R))

def build(k,m):
    if m==1:return 'X'*(k-1)+'.'
    if m==2:return '.'+'X'*(k-2)+'..'
    return 'X'+''.join('.'+'X'*(k-3)+'.' if i%2 else '..' for i in range(1,m))+'.'+'X'*(k-2 if m%2 else 1)

def targets(board,k):
    masks=[];i=0
    for a in board:
        masks.append(1<<i if a=='.' else 0)
        if a=='.':i+=1
    return minimal(sum(masks[j:j+k]) for j in range(len(masks)-k+1))

def main():
    count=0
    n=9
    for f in antichains(n):
        m=chain(f)
        t=999 if m==999 else 1+(m-1).bit_length()
        if t!=turns(f):raise ValueError((f,m,t,turns(f)))
        count+=1
    print(f"{count:,} interval antichains on {n} ordered sites agree with direct minimax.")
    count=0
    for k in range(3,15):
        for m in range(1,80):
            s=build(k,m)
            req=k-1 if m==1 else k-2 if m==2 else 2*(k-2)+(k-3)*((m-3)//2)
            if chain(targets(s,k))!=m or s.count('X')!=req or s.count('.')!=2*m-1:
                raise ValueError((s,k,m,req))
            count+=1
    print(f"{count:,} constructions checked for 3 <= k <= 14 and 1 <= m <= 79.")
    for m in [1,2,3,4,5,9]:
        print("k=7, links",m,"word",build(7,m))
if __name__=="__main__":main()

