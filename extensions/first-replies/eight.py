"""Check the genuine infinite plane k=8 construction with a 6 by 6 period."""
from itertools import product
from collections import Counter
from check import GOALS, ORDER, lines, test_local, options

UNITS=[
    ('T', [(0,4),(-1,5),(-1,4),(1,4),(-1,6),(0,5)]),
    ('T', [(2,0),(3,1),(2,1),(2,-1),(4,1),(3,0)]),
    ('F', [(3,2),(4,3),(5,2),(4,2),(3,4),(3,3)]),
    ('F', [(0,3),(1,2),(2,3),(1,3),(0,1),(0,2)]),
    ('F', [(0,0),(1,0),(1,1),(2,2),(1,-1),(-1,1)]),
    ('F', [(3,5),(4,5),(4,6),(2,4),(4,4),(5,3)]),
]
STEPS=[(1,0),(0,1),(1,1),(-1,1)]
def assignment():
    lookup={}
    for i,(c,ps) in enumerate(UNITS):
        assert c in ("T","F")and len(ps)==6
        for a,(x,y)in zip(ORDER,ps):
            assert (x%6,y%6)not in lookup
            lookup[x%6,y%6]=(i,a,x,y)
        z=dict(zip(ORDER,ps))
        for piece in GOALS[c]:
            assert lines([z[a]for a in piece])
    assert len(lookup)==36
    return lookup

def examine():
    lookup=assignment()
    stats=Counter();roles=Counter()
    for x,y in product(range(6),repeat=2):
        for dx,dy in STEPS:
            data={}
            for j in range(8):
                u,v=x+j*dx,y+j*dy
                n,a,p,q=lookup[u%6,v%6]
                i=(u-p)//6;k=(v-q)//6
                assert (p+6*i,q+6*k)==(u,v)
                data.setdefault((n,i,k),set()).add(a)
            hits=[]
            for (n,i,k),names in data.items():
                for segment in GOALS[UNITS[n][0]]:
                    if set(segment)<=names:
                        hits.append((n,i,k,segment))
                        roles[n,segment]+=1
            assert hits,(x,y,dx,dy)
            stats[len(hits)]+=1
    print("PASS plane k=8. All 36 residues unique. Multiplicities:",dict(stats))
    print("Windows through each protected segment",sorted(roles.items()))
    return stats,roles

def plane_reply(board, move):
    """Coordinates are arbitrary integer pairs, all moves stay on the plane."""
    if move in board:raise ValueError("Occupied site")
    x,y=move
    i,a,u,v=assignment()[x%6,y%6]
    c,ps=UNITS[i]
    pos={j:(r+x-u,s+y-v)for j,(r,s) in zip(ORDER,ps)}
    state={n:board.get(p,".") for n,p in pos.items()}
    w=next(options(c,state,a))
    if w is not None:return pos[w]
    t=0
    while (t,0)in board or (t,0)==move:t+=1
    return t,0

def lines_and_gaps():
    sets={};coverage=Counter()
    for n,(c,ps) in enumerate(UNITS):
        co=dict(zip(ORDER,ps))
        for g in GOALS[c]:
            (x,y),*rest=[co[a] for a in g]
            for d,f in enumerate((lambda x,y:y,lambda x,y:x,
                                  lambda x,y:x-y,lambda x,y:x+y)):
                if all(f(i,j)==f(x,y) for i,j in rest):break
            else:raise ValueError(g)
            key=d,f(x,y)%6
            assert key not in sets
            axis=int(d==1)
            u=min(co[a][axis] for a in g)
            delta=max(co[a][axis] for a in g)-u
            assert 1<=delta<=2
            sets[key]=(n+1,g,u%6,delta)
    assert len(sets)==24
    missing=[]
    lookup=assignment()
    for x,y in product(range(6),repeat=2):
        for d,(dx,dy)in enumerate(((1,0),(0,1),(1,1),(1,-1))):
            index=(y,x,x-y,x+y)[d]%6
            n,g,start,span=sets[d,index]
            expected=(span==2 and ((x if d!=1 else y)-start)%6==1)
            letters={}
            for j in range(7):
                z,w=x+dx*j,y+dy*j
                i,a,u,v=lookup[z%6,w%6]
                letters.setdefault((i,z-u,w-v),set()).add(a)
            found=any(set(t)<=marks for (i,_,_),marks in letters.items()
                      for t in GOALS[UNITS[i][0]])
            assert found== (not expected)
            if expected:missing.append((x,y,d))
            coverage[d,span]+=1
    assert len(missing)==18
    for d in range(4):print('Carrier classes',d,[sets[d,i]for i in range(6)])
    print("PASS true sevens outside these specific guards",len(missing),"of 144")
    return missing

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not use -O")
    for c in ("T","F"):test_local(c)
    s,t=examine()
    assert s=={1:138,2:6}
    lines_and_gaps()

