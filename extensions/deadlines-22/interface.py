"""Independent truth-table check for the single-interface substitution rule.
No move pruning other than literal removal of redundant winning sets.
Black wins upon completing a goal, White wins upon blocking them all.
"""
from functools import lru_cache
from itertools import combinations
from collections import Counter
from random import Random


def minimal(family):
    result=[]
    for x in sorted(set(family),key=lambda e:(e.bit_count(),e)):
        if not any(e & x == e for e in result):
            result.append(x)
    return tuple(result)


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask-1


@lru_cache(maxsize=200000)
def holds(a):
    if not a:
        return True
    if any(e.bit_count()<2 for e in a):
        return False
    active=0
    for e in a:
        active |= e
    for b in bits(active):
        if not any(holds(minimal(e^b if e&b else e for e in a if not e&w))
                   for w in bits(active^b)):
            return False
    return True


def grade(a,f,d):
    if not holds(minimal(a)):
        return 0
    if holds(minimal(a+f)):
        return 3
    return 2 if holds(minimal(a+tuple(x|d for x in f))) else 1


def antichains(n):
    def build(s,left):
        yield s
        while left:
            x,*left=left
            yield from build(s+(x,),[y for y in left if x&y != x])
    return list(build((),list(range(1<<n))))


def blocks(n):
    fam=antichains(n)
    for a in fam:
        for f in fam:
            yield a,f,grade(a,f,1<<n)


def experiment(m,n,first,second):
    dummy=1<<(m+n)
    hist=Counter()
    for a,f,x in first:
        for b0,g0,y in second:
            b=tuple(i<<m for i in b0)
            g=tuple(j<<m for j in g0)
            goals=tuple(i|j for i in f for j in g)
            p=grade(a+b,goals,dummy)
            q=grade(a+b,f+g,dummy)
            assert (p==3)==(x+y>=4),(x,y,a,b,f,g,p)
            assert p==(min(3,x+y-1) if x*y else 0)
            assert q==(max(1,x+y-3) if x*y else 0)
            hist[x,y]+=1
    print('PASS',m,n,'tested',sum(hist.values()),'grades',sorted(hist.items()),flush=True)


def sample(r,n,k):
    masks=list(range(1,1<<n))
    g=[a for a in masks if a.bit_count()>=2]
    out=[]
    for _ in range(k):
        a=minimal(r.sample(g,r.randrange(n+1)))
        f=minimal(r.sample(masks,r.randrange(n+1)))
        out.append((a,f,grade(a,f,1<<n)))
    return out


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for n in range(4):
        B=list(blocks(n))
        assert len(B)==[4,9,36,400][n]
        experiment(n,n,B,B)
    # Includes more than one external trace on both sides.
    r=Random(113916)
    experiment(4,4,sample(r,4,95),sample(r,4,95))
    experiment(5,5,sample(r,5,36),sample(r,5,36))
    print('PASS: empty target families, empty targets, both compositions.')

