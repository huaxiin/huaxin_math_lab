"""Certify a completely open four-row interface, including its exact local deadline."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

from check_oriented_seams import catalog, ordinary, translate


def edge_mask(g, size):
    return sum(1 << (4*y+x) for x,y in g if 0 <= y < size)


def minimal(goals):
    result = []
    for g in sorted(set(goals),key=lambda v:(v.bit_count(),v)):
        if not any(h & g == h for h in result):
            result.append(g)
    return tuple(result)


def bridge(left,right,templates,length=4):
    n,c,r = left
    m,d,s = right
    local = ({translate(p,-n) for p in templates[left]} |
             {translate(p,length) for p in templates[right]})
    holes = {(c,r-n),(d,s+length)}
    return minimal(edge_mask(g,length) for g in ordinary(-n,length+m)
                   if not g & holes and not any(p <= g for p in local))


def bits(m):
    while m:
        u=m&-m
        yield u
        m-=u


@lru_cache(maxsize=100000)
def paired(goals):
    if not goals:
        return True
    for u,v in combinations(bits(goals[0]),2):
        e=u|v
        if paired(minimal(g&~e for g in goals if g&e != e)):
            return True
    return False


def exact_deadline(goals):
    @lru_cache(maxsize=200000)
    def win(black,white,budget):
        alive=minimal(g&~black for g in goals if not g&white)
        if paired(alive):
            return True
        if not budget or any(g.bit_count()<2 for g in alive):
            return False
        empty=65535 ^ (black|white)
        moves=sorted(bits(empty),key=lambda u:-sum(16>>g.bit_count() for g in alive if u&g))
        for b in moves:
            new_black=black|b
            residual=[g&~b for g in alive]
            if 0 in residual:
                return False
            threats={g for g in residual if g.bit_count()==1}
            if len(threats)>1:
                return False
            replies=threats if threats else (w for w in moves if w!=b)
            if not any(win(new_black,white|w,budget-1) for w in replies):
                return False
        return True
    for k in range(9):
        if win(0,0,k):
            return k
    return None


def main():
    ext=Path(__file__).resolve().parents[2]
    T=catalog(ext)
    families={}
    for n,m,c,d in product((7,8),(7,8),(1,2),(1,2)):
        a,b=(n,c,n-1),(m,d,0)
        gs=bridge(a,b,T)
        reference = [sum(1 << (4*y+x) for x in range(4)) for y in range(4)]
        reference += [sum(1<<v for v in edge) for edge in [
            (0,5,10,15),(3,6,9,12),(2,5,8),(1,6,11),(7,10,13),(4,9,14)]]
        reference += [sum(1<<(4*y+x) for y in range(4))
                      for x in range(4) if c!=d or c!=x]
        if gs != minimal(reference):
            raise AssertionError(("incorrect bridge formula",a,b,gs))
        families.setdefault(gs,[]).append((n,m,c,d))
    for gs,cases in families.items():
        k=exact_deadline(gs)
        if k != (3 if cases[0][2]==cases[0][3] else 5): raise AssertionError(cases)
        print(len(cases),"interfaces;",len(gs),"minimal targets; optimum local deadline",k,flush=True)
    if len(families)!=3:
        raise AssertionError("unexpected target families")


if __name__=="__main__":
    main()
