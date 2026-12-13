"""Certificate for the extra 2 orbits and the 16 individual obstructions.

The short targets here are obligations in addition to the real windows.
A forced short target does NOT demonstrate a black win in ordinary k=7.
No search for an unbounded game is used.
"""
from functools import lru_cache
from itertools import product, combinations
from collections import Counter
from eight import assignment, UNITS, GOALS, ORDER, lines_and_gaps

EMPTY=frozenset()
PORTS=("zu","bw")
# The 19 clauses in Switch.lean, translated using c=z,d=u,e=v,f=w.
# Each pair (s,t) forbids s entirely black with t free of white.
RULES=(
    ("v","abz"), ("z","abv"), ("v","abw"), ("w","ab"), 
    ("b","a"), ("u","az"), ("z","au"), ("vw","a"), 
    ("a","b"), ("aw","v"), ("av","w"), ("uw","bzv"), 
    ("uv","bz"), ("vw","bz"), ("zw","bv"), ("zv","b"), 
    ("bu","zv"), ("bv","z"), ("bz","v"))
def safe(B,W):
    return not any(B.issuperset(s) and W.isdisjoint(t) for s,t in RULES)
def won(k,B):
    return any(B.issuperset(g)for g in GOALS[k])

def moves(B,W):
    return set(ORDER)-B-W

@lru_cache(None)
def holds(k,B,W,reserve=False):
    """Ordinary survival, or survival while freeing the reply on a signal."""
    if won(k,B):return False
    for x in moves(B,W):
        b=B|{x}
        if holds(k,b,W,reserve):continue
        if reserve and any(x in s and b.issuperset(s)for s in PORTS):return False
        if not any(holds(k,b,W|{y},reserve)for y in moves(b,W)):return False
    return True

def local():
    assert holds("F",EMPTY,EMPTY,True)
    valid=attacks=signals=0
    for a in product(".BW",repeat=6):
        B,W=[frozenset(i for i,j in zip(ORDER,a)if j==m)for m in "BW"]
        assert safe(B,W)==holds("F",B,W,True)
        if not holds("F",B,W,True):continue
        valid+=1
        assert not won("F",B)
        for x in moves(B,W):
            attacks+=1
            b=B|{x}
            # Any extra white stone is harmless, even if provided externally.
            assert holds("F",B,W|{x},True)
            if any(x in s and b.issuperset(s)for s in PORTS):
                signals+=1
                assert holds("F",b,W,True)
            else:
                assert holds("F",b,W,True)or any(
                    holds("F",b,W|{y},True) for y in moves(b,W))
    assert (valid,attacks,signals)==(304,577,68)
    print("PASS F: valid",valid,"legal moves",attacks,"port completions",signals)
    # Both ports can be simultaneously initialized. b forces a, z forces v.
    B=W=EMPTY
    for x,y in [('b','a'),('z','v')]:
        assert viable("F",B,W,x)==[y]
        B=B|{x};W=W|{y}
    assert moves(B,W)==set("uw")
    assert all(W.intersection(g)for g in GOALS["F"])
    assert all(len(set(s)-B)==1 and not W.intersection(s)for s in PORTS)

def viable(k,B,W,x):
    """All replies that still allow White to defend the original short targets.
    '-' includes both passing and moves outside the component.
    """
    b=B|{x}
    return [y for y in ["-",*sorted(moves(b,W))]
            if holds(k,b,W if y=="-"else W|{y})]

@lru_cache(None)
def take(k,S,B=EMPTY,W=EMPTY,last=False):
    """Can black occupy S with no pass allowed to the defender?
    On the very last site of an entire real seven there is no need to
    keep white occupied.  None = no strategy, 0 = already attained.
    """
    if S&W:return None
    if S<=B:return (0,"")
    plans=[]
    for x in sorted(moves(B,W)):
        b=B|{x}
        if last and S<=b:
            plans.append((1,x));continue
        options=viable(k,B,W,x)
        if "-" in options:continue
        values=[take(k,S,b,W|{y},last)for y in options]
        if all(v is not None for v in values):
            plans.append((1+max((v[0] for v in values),default=0),x))
    return min(plans,default=None)

def verify_tree(k,S,B=EMPTY,W=EMPTY,last=False):
    if S<=B:return 0
    result=take(k,S,B,W,last)
    assert result is not None
    n,x=result
    assert x in moves(B,W)
    b=B|{x}
    if last and S<=b:return 1
    assert not holds(k,b,W) # White cannot pass or play outside.
    cost=1
    for y in moves(b,W):
        if holds(k,b,W|{y}):
            cost=max(cost,1+verify_tree(k,S,b,W|{y},last))
    assert cost==n
    return cost

def split(x,y,d):
    lookup=assignment()
    dx,dy=((1,0),(0,1),(1,1),(1,-1))[d]
    parts={}
    for j in range(7):
        r,s=x+dx*j,y+dy*j
        i,a,u,v=lookup[r%6,s%6]
        parts.setdefault((i,(r-u)//6,(s-v)//6),set()).add(a)
    assert sum(map(len,parts.values()))==7
    return {key:frozenset(letters)for key,letters in parts.items()}

def check_edges(gaps):
    # Shifts are counted in units of 6. C and D are the 3rd and 4th units.
    edges={(1,3,0):((3,0,0),(2,0,0)), (4,2,0):((2,0,0),(3,1,0))}
    assert edges.keys()<=set(gaps)
    for t,(src,dst)in edges.items():
        q=split(*t)
        assert UNITS[src[0]][0]==UNITS[dst[0]][0]=="F"
        assert q[src]==frozenset("zu")and q[dst]==frozenset("bw")
    # After all shifts each copy of C and of D has exactly one outgoing
    # and one incoming edge, using disjoint ports.
    assert Counter(a[0]for a,b in edges.values())=={2:1,3:1}
    assert Counter(b[0]for a,b in edges.values())=={2:1,3:1}
    print("PASS matching of translated ports for",list(edges))
    return edges

def obstructions(gaps,edges):
    count=Counter()
    for t in gaps:
        q=split(*t)
        last=[]
        for u,S in q.items():
            k=UNITS[u[0]][0]
            if take(k,S) is None:last.append(u)
        count[len(last)]+=1
        if t in edges:
            assert len(last)==2
            continue
        assert len(last)<=1
        order=[u for u in q if u not in last]+last
        cost=0;items=[]
        for u in order:
            k=UNITS[u[0]][0];s=q[u]
            cost+=verify_tree(k,s,last=u==order[-1])
            items.append(k+''.join(i for i in ORDER if i in s))
        print('ATTACK',t,"segments",*items,"max steps on surviving branches",cost)
    assert count=={0:10,1:6,2:2},count
    print("PASS preserving ALL local goals: added 2 together, other 16 impossible even separately.")
    print("Conditional optimum for this specific placement: 128/144 = 8/9.")

def seven_site_check():
    gs=("ab","acd","aef","bcg","bde")
    coords=dict(zip("abcdefg",[(0,0),(1,1),(0,1),(0,2),(2,0),(1,0),(2,1)]))
    table={"a":"b cd ef","b":"a cg de","c":"a bg de","d":"b ac ef",
           "e":"b af cd","f":"a bc de","g":"b ac ef"}
    for x in coords:
        y,p,q=table[x].split()
        assert len(set(x+y+p+q))==6
        assert all(y in g or set(p)<=set(g)or set(q)<=set(g)for g in gs)
    hit=set()
    for g in gs:
        z={coords[a]for a in g}
        x,y=coords[g[0]]
        for u,v in [(1,0),(0,1),(1,1),(1,-1)]:
            for i in range(7):
                w=frozenset((x+(j-i)*u,y+(j-i)*v)for j in range(7))
                if z<=w:hit.add(w)
    assert len(hit)==26
    print("PASS one seven-site part: 26 windows and all seven opening replies.")

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Do not use -O")
    seven_site_check()
    local()
    gaps=lines_and_gaps()
    edges=check_edges(gaps)
    obstructions(gaps,edges)

