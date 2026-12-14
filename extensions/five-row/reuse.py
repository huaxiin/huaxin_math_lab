"""Replay the existing 56 attacks and try all injections of their used
goals into same-size residual goals. This is a sufficient test only."""
from pathlib import Path
from collections import Counter
import sys
def bits(x):return frozenset(i for i in range(x.bit_length()) if x>>i&1)
def templates(root):
    for row in (root/'attacks.dat').read_text().splitlines():
        n,*data=map(int,row.split())
        dest=list(map(bits,data[:n]))
        seq=iter(data[n:])
        used=set()
        def visit(stones):
            count,b=divmod(next(seq),128)
            if not count:
                used.add(dest[b])
                need=dest[b]-stones
                assert len(need)<=1
                return need
            assert b not in stones and count>=2
            kids=[visit(stones|{b}) for j in range(count)]
            assert not frozenset.intersection(*kids)
            return frozenset({b}).union(*kids)
        support=visit(frozenset())
        assert next(seq,None)==None
        yield frozenset(used),support
def full(n):
    R=[frozenset({0,2,6}),frozenset({0,3,8}),frozenset({2,5}),frozenset({3,6,9}),frozenset({2,7,12}),frozenset({1,5,9}),frozenset({3,7,11,15,19}),frozenset({4,8,12,16})]
    for s,l in [(1,4),(3,4),(5,4),(4,7)]:
        for i in range(1,4*n+1):
            if i+(l-1)*s>4*n:continue
            if s==3 and i%4!=0:continue
            if s in (1,5) and i%4!=1:continue
            R.append(frozenset(range(i,i+s*l,s)))
    return R
from itertools import permutations
def embeds(pattern, board):
    pool={k:[e for e in board if len(e)==k] for k in set(map(len,pattern))}
    if any(len(pool[k])<sum(len(e)==k for e in pattern) for k in pool):return
    def match(P,sub,taken):
        if not P:
            yield taken
            return
        def score(e):
            return (len(pool[len(e)])if not sub else -sum(t in sub for t in e),len(pool[len(e)]),len(e),tuple(sorted(e)))
        p=min(P,key=score)
        A=tuple(sorted(p-sub.keys()))
        B=frozenset(sub[x] for x in p if x in sub)
        for g in pool[len(p)]:
            if (g&taken)!=B:continue
            for z in permutations(sorted(g-B)):
                yield from match(P-{p},sub|dict(zip(A,z)),taken|g)
    yield from match(pattern,{},frozenset())
def run(n=14):
    from verify5 import replay
    import json
    root=Path(__file__).resolve().parent
    T=list(templates(root))
    R=full(n)
    assert len(T)==56 and all(frozenset.union(*p)==v for p,v in T)
    assert len(set(R))==len(R)==3*n+2+4*max(0,n-6)
    out={}
    for b in range(4*n+1):
        board=[g-{b} for g in R]
        solutions=set(range(4*n+1))-{b}
        for g in board:
            if len(g)==1:solutions&=g
        for p,v in T:
            for U in embeds(p,board):
                solutions&=U
        if len(solutions)<4*n:out[b]=sorted(solutions)
    new,_=replay(json.loads((root/'attacks5.json').read_text(encoding='utf8')))
    assert all(set(new[b]) <= set(out[b]) for b in out)
    print("Old templates plus direct wins:", len(out),"openings,",sum(map(len,out.values())),"candidates")
    print("New witness on identical openings:",sum(len(new[b]) for b in out),"candidates")
    print("Additional constrained openings:",sorted(new.keys()-out.keys()))

if __name__=="__main__":run()
