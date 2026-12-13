"""Replay both strategy certificates for the 4 by 7 cylinder.
All calculations use Python integers and actual board labels, with no search
cache from the solver. Run on Python 3.10 or later, without -O.
"""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from collections import Counter
if not __debug__:
    raise SystemExit("Run without -O or -OO")
ROOT=Path(__file__).resolve().parent
ALL=(1<<28)-1
def bit(x,y):
    return 1<<(4*(y%7)+x)
lines=[sum(bit(x,y+s*x) for x in range(4)) for s in (0,1,-1) for y in range(7)]
lines.extend(sum(bit(x,y) for y in range(7)) for x in range(4))
assert len(set(lines))==25
assert all((a&b).bit_count()<=1 for a,b in combinations(lines,2))
assert all(sum(bool(e&(1<<i)) for e in lines)==4 for i in range(28))
assert all(2*(25-4*k)>28-2*k for k in range(4))
def bits(m):
    while m:
        yield m&-m
        m&=m-1
def matching(b,w):
    # Each target still to protect has two distinct demands.
    edges=sorted((g&~b for g in lines if not g&w),key=int.bit_count)
    if 2*len(edges)>28-(b|w).bit_count() or (edges and edges[0].bit_count()<2):
        return None
    owner={}
    def assign(index,seen):
        for point in bits(edges[index//2]):
            if point in seen: continue
            seen.add(point)
            if point not in owner or assign(owner[point],seen):
                owner[point]=index
                return True
        return False
    if any(not assign(i,set()) for i in range(2*len(edges))):
        return None
    z=[0]*len(edges)
    for point,i in owner.items():
        z[i//2]|=point
    assert all(a.bit_count()==2 and not a&~e for a,e in zip(z,edges))
    return z
def read(name):
    d={}
    for line in (ROOT/name).read_text(encoding="ascii").splitlines():
        b,w,*p=map(int,line.split())
        assert b>=0 and w>=0 and (b|w)<=ALL and not b&w and b.bit_count()==w.bit_count()
        assert (b,w) not in d and all(0<=x<28 for x in p)
        d[b,w]=tuple(1<<x for x in p)
    return d
def replay_lower():
    table=read('black4.txt')
    touched=set()
    endings=Counter()
    def visit(b,w):
        k=b.bit_count()
        live=[g for g in lines if not g&w]
        if any((g&~b).bit_count()<2 for g in live):
            endings['threat']+=1
            return
        if 25-len(live)+4*(4-k)<15:
            endings['capacity']+=1
            return
        assert k<4
        if (b,w) in touched:return
        touched.add((b,w))
        free=ALL^(b|w)
        x,=table[b,w]
        assert x&free
        for y in bits(free^x):
            visit(b|x,w|y)
    visit(0,0)
    assert touched==table.keys()
    print("Black strategy at depth 4:",len(touched),"nodes,",dict(endings))
def replay_upper():
    table=read('white5.txt')
    touched=set()
    leaves=Counter()
    sample=[]
    def visit(b,w):
        k=b.bit_count()
        assert k<=5
        if (b,w) not in table:
            witness=matching(b,w)
            assert witness is not None,(b,w)
            leaves[k]+=1
            if k==4 and not sample:sample.append((b,w,witness))
            return
        if (b,w) in touched:return
        touched.add((b,w))
        assert k<5 and all(g&~b for g in lines)
        free=ALL^(b|w)
        answer=table[b,w]
        assert len(answer)==free.bit_count()
        for x,y in zip(bits(free),answer):
            assert (free^x)&y and all(g&~(b|x) for g in lines)
            visit(b|x,w|y)
    for x in range(4):
        for y in range(7):
            # Normalize each of the 28 openings to one of two cases.
            def normalize(i):
                r,c=divmod(i,4)
                return bit(c if x<2 else 3-c,r-y)
            assert {sum(normalize(z.bit_length()-1) for z in bits(g)) for g in lines}==set(lines)
            assert normalize(4*y+x)==bit(min(x,3-x),0)
            assert normalize(4*y+3-x)==bit(3-min(x,3-x),0)
    for x in (0,1):
        visit(bit(x,0),bit(3-x,0))
    assert touched==table.keys()
    assert sample
    b,w,z=sample[0]
    print("White strategy at depth 5:",len(touched),"nodes, leaf checks by depth",dict(leaves))
    show=lambda m:tuple(x.bit_length()-1 for x in bits(m))
    print("Example reaching a pairing after four rounds:",show(b),show(w),list(map(show,z)))
if __name__=="__main__":
    replay_lower()
    replay_upper()
    print("PASS: e_per(7)=4 and d_per(7)=5.")
