"""Finite checks for the eight-cell shape. Only the Python standard library.

All (x,y) coordinates are integers.  A tile is indexed by the lower left
corner of its central two-by-two square, together with its sign.  Negative
sign reflects the positive template in y=1/2.  Its seven marked subsets
are exactly the FlatStar/Line of Uiterwijk (arXiv:1703.10678, Fig. 10).
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

LETTERS="abcdefgh"
BASE=((2,0),(0,0),(1,0),(0,2),(1,-1),(0,1),(1,1),(-1,1))
GOALS=("abc","adg","bdf","beh","bg","ceg","fgh")
DIRS=((1,0),(0,1),(1,1),(1,-1))
TRIPLES=tuple(g for g in GOALS if len(g)==3)

def template(i,j,s):
    return tuple((x+i,j+(y if s==1 else 1-y))for x,y in BASE)

def layer(x,y):
    """Representative mod <(4,0),(1,2)>."""
    return ((x-y//2)%4,y%2)

def groups():
    loc={layer(x,y):(x,y,l) for (x,y),l in zip(BASE,LETTERS)}
    assert len(loc)==8
    # A first response leaves three disjoint protective pairs.
    # After a black b the remaining pairs are ac,df,eh. After any
    # other opening apart from g, take b, then pair as forced by g
    # (adjusting the partner of g to the black opening).
    book={}
    for x in LETTERS:
        if x=="b":
            book[x]=("g","ac","df","eh")
        else:
            v=["ad","ce","fh"]
            if x!="g":
                v=[p.replace(x,"g")for p in v]
            book[x]=("b",*v)
    for x,(y,*pairs)in book.items():
        assert sorted(x+y+"".join(pairs))==list(LETTERS)
        assert all(y in g or any(set(t)<=set(g)for t in pairs)for g in GOALS)
    print("PASS eight openings",book)
    # Real windows are split by actual tiles, never just residue labels.
    seen=Counter()
    gaps=[]
    for d,(dx,dy)in enumerate(DIRS):
        v=[]
        for x,y in sorted(loc):
            hit=defaultdict(set)
            for t in range(9):
                X,Y=x+t*dx,y+t*dy
                u,w,l=loc[layer(X,Y)]
                hit[X-u,Y-w].add(l)
                if any(hit[X-u,Y-w].issuperset(g)for g in GOALS):break
            else:raise ValueError("missed nine")
            v.append(t+1)
            if t>=7:gaps.append((d,x,y))
            else:seen[d]+=1
        assert max(v)==(6,7,9,7)[d]
        print("minimum lengths in direction",DIRS[d],v)
    assert [seen[d]for d in range(4)]==[8,8,6,8]
    assert gaps==[(2,1,0),(2,1,1)]
    print("PASS 30 of 32. Missing sevens",gaps)

def all_lines():
    # Record EXACT intersections of a genuine seven with the template.
    # Each key is direction together with the centre coordinates.
    a=defaultdict(str)
    for l,(x,y)in zip(LETTERS,BASE):
        for d,(dx,dy)in enumerate(DIRS):
            for t in range(-3,4):
                a[d,x+dx*t,y+dy*t]+=l
    return {k:g for k,g in a.items()if len(g)>=2}

WINDOWS=all_lines()
PAIRS=sorted({v for v in WINDOWS.values()if len(v)==2})
assert len(PAIRS)==16 and {v for v in WINDOWS.values()if len(v)>=3}==set(TRIPLES)
assert len(WINDOWS)==66

def matching_test():
    # If all seven old obligations are retained, black can take every
    # missed intersection with no external reply available.
    assert all(len(g)<=2 or g in GOALS for g in WINDOWS.values())
    for v in list(LETTERS)+[g for g in PAIRS if g!="bg"]:
        def possible(x,y,pairs):
            return y not in v and all(not set(p)<=set(v)for p in pairs)
        assert possible("b","g",("ac","df","eh")) or possible("g","b",("ad","ce","fh"))
    print("PASS: every missed intersection is locally forcible under the seven obligations.")

def neighbour_test():
    """Exhaust the tiles needed for the box [-4,5]^2 around one positive tile.
    No assumptions at the boundary. Selected tiles must be disjoint even
    outside the box. A full tiling restricts to one of these exact covers.
    """
    o=frozenset(BASE)
    box=set(product(range(-4,6),repeat=2))
    rem=box-o
    labels={}
    by_site=defaultdict(list)
    # Every other tile in this enumeration meets rem. Any such tile
    # is obtained by aligning one of its eight points to one of rem.
    for x,y in sorted(rem):
        for s in [1,-1]:
            for u,v in template(0,0,s):
                key=x-u,y-v,s
                p=frozenset(template(*key))
                if not p.isdisjoint(o):continue
                labels[key]=p
                by_site[x,y].append(key)
    count=0
    def exact(free,used,chosen):
        nonlocal count
        if not free:
            count+=1
            def has(i,j,s=1):return (i,j,s) in chosen
            # A joined pair in offset (1,2) or (-3,2) forces a repeat.
            assert has(1,2)==has(-3,2)
            assert has(-1,-2)==has(3,-2)
            # The alternatives are horizontal rows or vertical columns.
            hor=has(-4,0) and has(4,0)
            ver=has(0,-4) and has(0,4)
            assert hor or ver
            if hor:
                assert (has(1,2) and has(-3,2)) != (has(-2,2,-1) and has(2,2,-1))
                assert (has(-1,-2) and has(3,-2)) != (has(-2,-2,-1) and has(2,-2,-1))
            if not any(has(i,j)for i,j in ((1,2),(-1,-2),(2,1),(-2,-1))):
                assert all(has(i,j,-1)for i,j in product([-2,2],repeat=2))
            return
        opts=None
        for u in sorted(free):
            nxt=[k for k in by_site[u] if used.isdisjoint(labels[k])]
            if not nxt:return
            if opts is None or len(nxt)<len(opts):opts=nxt
        for k in opts:
            exact(free-labels[k],used|labels[k],chosen|{k})
    exact(rem,o,set())
    assert count==5505
    print("PASS 5505 local covers, including unextendible boundary choices.")

# Colour twelve of the thirty-two types in a row.  Reflected rows are
# reflected in y=1/2 before this test, including the direction.
def marked(d,x,y,s):
    if s==-1:
        y=1-y
        if d>=2:d=5-d
    x%=4
    if d==0:return x+y==3
    if d==1:return x%2==y
    if d==2:return x+y==1
    return x%2!=y

def counts(word):
    # Row 0 of a normalized slab is at y=0. A seven meeting a tile on
    # at least two sites has centre in one of the five listed slabs.
    assert len(word)==5
    start=[0]
    for a,b in zip(word,word[1:]):
        start.append(start[-1]+(a if a==b else 2))
    def offset(i):return start[i+2]-start[2]
    def is_marked(d,x,y):
        j=y//2
        assert -2<=j<=2
        return marked(d,x-offset(j),y%2,word[j+2])
    c=Counter()
    for (d,x,y),g in WINDOWS.items():
        if word[2]==-1:
            if d>=2:d=5-d
            y=1-y
        if not is_marked(d,x,y):c[g]+=1
    return c

def disjointmatch():
    for i in range(5):
        for p in combinations(PAIRS,i):
            if len(set("".join(p)))==2*i:yield p

@lru_cache(None)
def black_wins(goals):
    """Independent minimax, used only as a cross-check of the exceptions."""
    if not goals:return False
    if len(min(goals,key=len))<=1:return True
    live=sorted(set("".join(goals)))
    return any(all(black_wins(tuple(sorted(g.replace(x,"")for g in goals if y not in g)))
                   for y in live if y!=x)for x in live)

def exception_tests():
    # Three forks after simple forced moves in a single shape.
    plans={("ae",):"abd",("dh",):"dba",("cf",):"cag",("ae","dh"):"adb"}
    for p,seq in plans.items():
        used=set("".join(p))
        g=(*p,*(t for t in TRIPLES if len(set(t)-used)>=2))
        b=set();w=set()
        for i,x in enumerate(seq):
            assert x not in b|w
            b.add(x)
            threats={frozenset(t)-b for t in g if w.isdisjoint(t)
                     and len(set(t)-b)==1}
            if i<2:
                assert len(threats)==1
                w.update(next(iter(threats)))
            else:assert len(threats)>=2
        assert black_wins(tuple(sorted(g)))
    print("PASS explicit black forks for all four exceptions.")

def budget():
    assert all(sum(marked(d,x,y,s)for d,x,y in product(range(4),range(4),range(2)))==12
               for s in [-1,1])
    choices=list(disjointmatch())
    assert [sum(len(m)==i for m in choices)for i in range(5)]==[1,16,68,78,11]
    kinds=set(); exceptions=set()
    for word in product([-1,1],repeat=5):
        c=counts(word)
        kinds.add(tuple(c[t] for t in sorted(set(WINDOWS.values()))))
        assert sum(c[g]for g in GOALS)==18
        for p in choices:
            used=set("".join(p))
            # A triple is possible only if it contains a protected
            # pair or contains at least two points outside the matching.
            triples=[t for t in TRIPLES if len(set(t)-used)>=2 or
                     any(set(u)<=set(t)for u in p)]
            val=sum(c[t]for t in p)+sum(c[t]for t in triples)
            if val<=18:continue
            exceptions.add(p)
            assert p in [("ae",),("dh",),("cf",),("ae","dh")]
            assert val<=20
            assert all(c[t]>=val-18 for t in triples)
            assert all(len(set(t)-used)>=2 for t in triples)
    assert len(kinds)==4 and len(exceptions)==4
    print("PASS 32 slab words x 174 matchings, at most 18 unmarked per tile.")
    print("Sharp bound for independent groups of this shape: (12+18)/32 = 15/16.")

def main():
    if not __debug__:raise RuntimeError("run without -O")
    groups()
    matching_test()
    neighbour_test()
    exception_tests()
    budget()
if __name__=="__main__":main()

