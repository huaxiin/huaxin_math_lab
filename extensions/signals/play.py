"""Plain replay on the infinite empty board. X is Maker, O is Breaker.
No game tree or finite boundary is used. Run with Python 3.10+.
"""
DIRS=((0,1),(1,1),(-1,1),(1,0))
black_plan=[(5,1),(1,0),(2,-1),(3,0),(3,-1),(-1,1),(7,-1),(6,1),
            (6,0),(3,-3),(1,-1),(6,2),(4,0),(2,-2),(0,0),(5,0),(2,0)]
expected=[(5,2),(1,1),(0,1),(4,1),(3,1),(-1,2),(8,-1),(7,1),
          (4,2),(3,-2),(4,-1),(6,3),(7,3),(1,-3),(-2,2),(7,0)]

def add(p,d,t):
    return (p[0]+d[0]*t,p[1]+d[1]*t)

def through(p):
    for i,d in enumerate(DIRS):
        for j in range(7):
            yield i,{add(p,d,k-j) for k in range(7)}

def inspect(p,black,white,tags):
    candidates=[]
    for i,line in through(p):
        if not line.isdisjoint(white):continue
        rank=len(line & black)
        fresh=all(tags.get(y)!=i for y in line)
        candidates.append((rank,fresh,-i))
    if not candidates:return None
    rank,fresh,neg=max(candidates)
    i=-neg
    if rank==7:return (None,rank,fresh,i)
    for sign in (1,-1):
        for j in range(1,7):
            q=add(p,DIRS[i],j*sign)
            if q in white: break
            if q not in black:return (q,rank,fresh,i)
    raise AssertionError("Live window has no hole")

def play(seq,verbose=True):
    b,w,tags=set(),set(),{}
    for j,p in enumerate(seq,1):
        if p in b|w: raise ValueError(("Illegal",j,p))
        b.add(p)
        result=inspect(p,b,w,tags)
        if result is None:raise ValueError("Off-area reply not specified in this example")
        q,r,f,i=result
        if verbose:print(f"{j:2}  X {p!s:9}  O {q!s:9}  rank {r}  fresh {int(f)}  d {DIRS[i]}")
        if r==7:return j,b,w,tags
        if q in b|w:raise ValueError(("Illegal reply",j,q))
        w.add(q)
        tags[p]=i
        if any(line<=w for k,line in through(q)):raise ValueError("White made a seven")
    return None,b,w,tags

if __name__=='__main__':
    j,b,w,tags=play(black_plan)
    if (j,w)!=(17,set(expected)) or not {(i,0) for i in range(7)} <= b:
        raise AssertionError("Unexpected final position")
    if any(inspect(p,set(black_plan[:i+1]),set(expected[:i]),{v:tags[v] for v in black_plan[:i]})[0]!=expected[i]
           for i,p in enumerate(black_plan[:-1])):raise AssertionError("Different reply order")
    print("PASS. Black wins on move 17 against this particular reply rule.")

