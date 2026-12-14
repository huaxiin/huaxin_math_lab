"""Compute exact two-ply entry conditions for J5. Write a small DAG of
black forcing attacks. The DAG can be checked without this solver."""
from pathlib import Path
import json
from functools import lru_cache
def front(n):
    def row(c,r):return 1+c+4*r
    edges=[{0,2,6},{0,3,8},{2,5},{3,6,9},{2,7,12},{1,5,9},{3,7,11,15,19},{4,8,12,16}]
    edges.extend({row(x,t) for x in range(4)} for t in range(n))
    for r in range(n-3):
        edges.extend([{row(x,r+x) for x in range(4)},{row(x,r+3-x) for x in range(4)}])
    edges.extend({row(x,r+y) for y in range(7)} for x in range(4) for r in range(n-6))
    return tuple(sorted(sum(1<<i for i in e) for e in edges))
def moves(H):
    votes={}
    for e in H:
        wt=1<<(8-e.bit_count())
        while e:
            v=e&-e
            votes[v]=votes.get(v,0)+wt
            e-=v
    return sorted(votes,key=votes.get,reverse=True)
@lru_cache(None)
def safe(H):
    if not H:return True
    if any((g&(g-1))==0 for g in H):return False
    for b in moves(H):
        K=tuple(g&~b for g in H)
        singles={g for g in K if (g&(g-1))==0}
        if len(singles)>1:return False
        if not any(safe(tuple(sorted(g for g in K if not g&w))) for w in (singles or moves(K))):
            return False
    return True
def exact(n=5):
    H=front(n)
    result={}
    for b in range(4*n+1):
        def response(w):
            return safe(tuple(sorted(g&~(1<<b) for g in H if not g&(1<<w))))
        if response(4*n+1):continue
        result[b]=[w for w in range(4*n+1) if w!=b and response(w)]
    return result

def residual(b,w):
    return tuple(sorted(g&~(1<<b) for g in front(5) if not g&(1<<w)))

# A node lists a black move followed by references to continuations.
# Each continuation has a support of future black moves. If all supports
# have empty intersection then any white reply leaves one untouched.
book=[]
ids={}
def node(action,kids):
    obj=(action.bit_length()-1,*sorted(set(kids)))
    if obj not in ids:
        ids[obj]=len(book)
        book.append(obj)
    return ids[obj]

@lru_cache(None)
def witness(H):
    for g in H:
        if g.bit_count()==1:
            return node(g,()),g
    for b in moves(H):
        K=tuple(g&~b for g in H)
        opts=moves(K)
        common=sum(opts)
        support=b
        kids=[]
        while common:
            w=next(x for x in opts if common&x)
            T=tuple(sorted(g for g in K if not g&w))
            if safe(T):break
            idx,s=witness(T)
            assert not (s&w) and not (s&b)
            common&=s
            kids.append(idx)
            support|=s
        if kids and not common:
            return node(b,kids),support
    raise RuntimeError("missing witness")

def build():
    assert safe(front(5))
    table=exact()
    print("J5 nontrivial openings:",len(table),"retained local replies:",sum(map(len,table.values())))
    print("memoized states:",safe.cache_info().misses,flush=True)
    roots=[]
    for b,keep in table.items():
        remaining=set(range(22))-{b}-set(keep)
        while remaining:
            w=max(remaining) # 21 denotes any white move outside the 21-cell set.
            idx,s=witness(residual(b,w))
            assert not (s&(1<<w)) and not (s&(1<<b))
            roots.append((b,idx))
            remaining={v for v in remaining if (1<<v)&s}
    # Drop unsuccessful branches produced before a successful move was found.
    used=set()
    def walk(i):
        if i in used:return
        used.add(i)
        for j in book[i][1:]:walk(j)
    for _,i in roots:walk(i)
    mapping={i:j for j,i in enumerate(sorted(used))}
    data=dict(nodes=[[book[i][0]]+[mapping[j] for j in book[i][1:]] for i in sorted(used)],
              roots=[[b,mapping[i]] for b,i in roots])
    Path(__file__).with_name("attacks5.json").write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf8')
    print(len(roots),"root attacks,",len(used),"distinct nodes")
    print(table)

if __name__=="__main__":build()
