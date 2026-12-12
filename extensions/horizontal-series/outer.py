"""Outer-row robust matching automaton. Integer indices start at 0."""
from collections import Counter
from itertools import product
from functools import lru_cache
S=(0,2,3)
E=len(S)

def alphabet(minlength=8, maxlength=15, aligned=False):
    return tuple((m,l,c) for m,l,c in product((2,3),range(4),range(4))
                 if minlength<=4*m+l+c<=maxlength and (not aligned or not l))

def codes(goal):
    m,l,c=goal
    return m,max(i for i,r in enumerate(S) if r<4-l),min(i for i,r in enumerate(S) if r>=c)

empty=(E,-1,(E,)*E)
start=(E,(),())

def add(sym,g):
    a,b,h=sym
    m,d,e=codes(g)
    if m==2:
        return min(a,e),max(b,d),h
    return a,b,tuple(min(v,e) if j<=d else v for j,v in enumerate(h))

def letter(gs):
    s=empty
    for g in gs:
        s=add(s,g)
    return s

def weights(gs):
    counts=Counter({empty:1})
    for g in gs:
        update=Counter()
        for s,n in counts.items():
            update[add(s,g)]+=n
        counts+=update
    assert sum(counts.values())==2**len(gs)
    return counts

def minimal(pairs):
    out=[]
    y=E
    for a,b in sorted(pairs):
        if b<y:
            out.append((a,b))
            y=b
    return tuple(out)

def step(q,s):
    prev,inc,nxt=q
    a,b,h=s
    if (a<E and prev<E) or (inc and inc[0][0]<=b):
        return None
    pool=[(t,h[r]) for r,t in inc if h[r]<E]
    if prev<E and h[0]<E:
        pool.append((prev,h[0]))
    return a,nxt,minimal(pool)

def build(gs):
    freq=weights(gs)
    state=[start]
    index={start:0}
    M=[]
    for q in state:
        row=Counter()
        for sym,w in freq.items():
            r=step(q,sym)
            if r is None:
                continue
            if r not in index:
                index[r]=len(state)
                state.append(r)
            row[index[r]]+=w
        M.append(dict(row))
    return state,M

def terms(M,n):
    v=[1]+[0]*(len(M)-1)
    for _ in range(n):
        yield sum(v)
        f=[0]*len(M)
        for i,x in enumerate(v):
            if x:
                for j,w in M[i].items():
                    f[j]+=x*w
        v=f

def lump(M):
    color=[0]*len(M)
    while True:
        index={}
        col=[]
        for row in M:
            f=Counter()
            for j,w in row.items():
                f[color[j]]+=w
            s=tuple(sorted(f.items()))
            col.append(index.setdefault(s,len(index)))
        if col==color:
            return [dict(k) for k in index]
        color=col

