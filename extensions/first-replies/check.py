"""Independent cell-by-cell checker of both infinite-strip constructions.

Use Python 3.10+ without -O. Coordinates are (column,row), row 0 at the
bottom. Only the standard library is used. The Lean files are not inputs.
"""
from itertools import combinations, count, product
from pathlib import Path
import argparse
import hashlib
import random

# a,b,z,u,v,w are the labels in the paper. T uses uvw, F uses avw.
ORDER="abzuvw"
LAYOUT={
7: [
    ('P', [(0,0),(1,0)]),
    ('T', [(0,1),(1,1),(0,2),(0,4),(-1,3),(-3,1)]),
    ('T', [(0,5),(1,5),(1,6),(-1,4),(1,2),(3,0)]),
    ('T', [(1,4),(3,4),(2,3),(4,1),(4,5),(4,0)]),
    ('T', [(2,2),(3,2),(3,1),(1,3),(3,5),(4,6)]),
    ('P', [(2,6),(3,6)]),
    ('T', [(3,3),(5,3),(4,2),(2,4),(2,0),(2,5)]),
],
8: [
    ('P', [(0,0),(1,0)]),
    ('P', [(3,7),(4,7)]),
    ('P', [(-1,0),(0,1)]),
    ('P', [(2,7),(3,6)]),
    ('P', [(-1,2),(1,4)]),
    ('P', [(2,5),(4,3)]),
    ('T', [(1,1),(2,1),(2,2),(4,4),(2,6),(8,0)]),
    ('T', [(-2,6),(-1,6),(-1,5),(1,3),(-1,1),(5,7)]),
    ('T', [(3,2),(4,2),(4,1),(2,3),(4,5),(6,7)]),
    ('T', [(0,5),(1,5),(1,6),(-1,4),(1,2),(3,0)]),
    ('F', [(5,3),(6,3),(6,4),(3,1),(6,2),(1,7)]),
    ('F', [(2,4),(3,4),(3,3),(0,6),(3,5),(-2,0)]),
]}
PERIOD={7:5,8:6}
GOALS={'P':['ab'],'T':['ab','azu','bzv','uvw'],'F':['ab','azu','bzv','avw']}
OPENING={
  'T':[('b','zu vw'),('a','zv uw'),('a','bv uw'),('a','bz vw'),('b','az uw'),('u','ab zv')],
  'F':[('b','zu vw'),('a','zv'),('a','bv'),('a','bz'),('a','bz'),('a','bz')]}
# Each pair of strings encodes (A,S), not (A,S minus A).
BASE=[('a','ab'),('b','ab')]
COMMON=BASE+[(x+y,g) for g in ('azu','bzv')for x,y in combinations(g,2)]
CROSS=[('z','abzu'),('z','abzv'),('u','abzu'),('v','abzv')]
RULES={
'P': BASE,
'T': COMMON+[('uv','uvw'),('w','uvw')]+CROSS+
     [('bu','bzuvw'),('zu','bzuvw'),('av','azuvw'),('zv','azuvw')],
'F': COMMON+[(x+y,'avw')for x,y in combinations('avw',2)]+CROSS+
     [('v','abvw'),('w','abvw'),('zv','azuvw'),('uv','azuvw'),
      ('zw','azuvw'),('uw','azuvw')]}

def holds(p,black,scope):
    return all(p[t]=="B"for t in black) and all(p[t]!="W"for t in scope)

def valid(k,p):
    return all(not holds(p,a,s)for a,s in RULES[k])

def safe(k,p):
    return all(any(p[t]!="B"for t in g)for g in GOALS[k])

def options(k,p,x):
    """White choices restoring the invariant, passing listed last."""
    assert valid(k,p)and p[x]=="."
    q=dict(p);q[x]="B"
    for y in [i for i in p if q[i]=="."]+[None]:
        r=dict(q)
        if y is not None:r[y]="W"
        if valid(k,r):yield y

def opening(k):
    for first,(response,rest)in zip(ORDER,OPENING[k]):
        pairs=rest.split()
        cells=first+response+"".join(pairs)
        assert len(cells)==len(set(cells))and set(cells)<=set(ORDER)
        for g in GOALS[k]:
            assert response in g or any(set(r)<=set(g)for r in pairs),(k,first,g)
        # This checks the shorter pairing proof of ordinary defense.
        # The invariant proof is checked separately, on every safe state.

def test_local(k):
    letters=ORDER[:2]if k=='P'else ORDER
    for a,s in RULES[k]:
        assert set(a)<=set(s)<=set(letters)
        assert any(set(s)<=set(g+h)for g in GOALS[k]for h in GOALS[k])
    assert valid(k,dict.fromkeys(letters,"."))
    total=live=cases=0
    for state in product(".BW",repeat=len(letters)):
        p=dict(zip(letters,state));total+=1
        if not valid(k,p):continue
        live+=1
        assert safe(k,p)
        for x in letters:
            if p[x]!=".":continue
            cases+=1
            assert list(options(k,p,x)),(k,p,x)
            assert safe(k,{**p,x:"B"})
            assert valid(k,{**p,x:"W"})
    assert (total,live,cases)==dict(P=(9,6,4),T=(729,312,608),F=(729,334,654))[k]
    if k!='P':
        opening(k)
        q=dict.fromkeys(letters,".")
        assert not valid(k,{**q,"z":"B"})
        for w in "ab":assert valid(k,{**q,"z":"B",w:"W"})
        print("Initial replies",k,[(x,"".join(y or "-"for y in options(k,q,x)))for x in q])
    print("PASS",k,len(RULES[k]),"rules",total,"colorings",live,"valid",cases,"legal attacks")

def all_sevens(x,h):
    for y in range(h):yield {(x+i,y)for i in range(7)}
    for y in range(h-6):yield {(x,y+i)for i in range(7)}
    for y in range(h-6):yield {(x+i,y+i)for i in range(7)}
    for y in range(h-6):yield {(x+i,y+6-i)for i in range(7)}

def lower():
    g=[{(x+i,y)for i in range(7)}for x in range(0,28,7)for y in range(7)]
    g+=[goal for x in range(28)for goal in list(all_sevens(x,7))[7:8]]
    g+=[goal for x in range(22)for goal in list(all_sevens(x,7))[8:]]
    assert len(g)==100 and len(set.union(*g))==196
    assert all(len(z)==7 and all(0<=x<28 and 0<=y<7 for x,y in z)for z in g)
    assert all(len(a&b)<=1 for a,b in combinations(g,2))
    print("PASS lower-bound geometry: 100 windows, 196 sites, 2*100-196 = 4.")

def lines(points):
    return any(len({f(x,y)for x,y in points})==1
               for f in (lambda x,y:x,lambda x,y:y,lambda x,y:x-y,lambda x,y:x+y))

def lookup(h):
    out={};P=PERIOD[h]
    for j,(k,ps)in enumerate(LAYOUT[h]):
        assert len(ps)==(2 if k=='P'else 6)
        for (x,y),a in zip(ps,ORDER):
            assert 0<=y<h and (x%P,y)not in out
            out[x%P,y]=(j,a,x)
    return out

def translate(h,j,t):
    return {a:(x+PERIOD[h]*t,y)for a,(x,y)in zip(ORDER,LAYOUT[h][j][1])}

def geometry(h,details=False):
    names=lookup(h);P=PERIOD[h]
    free=[(x,y)for y in range(h)for x in range(P)if (x,y)not in names]
    assert free==([(0,6)]if h==7 else [])
    print("PASS height",h,"period",P,"unused residue classes",free)
    bases=[]
    for j,(k,ps)in enumerate(LAYOUT[h]):
        p=translate(h,j,0)
        for g in GOALS[k]:
            coords={p[c]for c in g}
            assert lines(coords)
            bases.append((j,g,coords))
    total=doubles=0
    for x in range(P):
        for i,win in enumerate(all_sevens(x,h)):
            # Match one reference point to any site of the actual seven.
            # This enumerates every possible translation, not just nearby ones.
            found=[]
            for j,g,coords in bases:
                a,b=min(coords)
                for u,v in win:
                    if b==v and (u-a)%P==0 and {(z+u-a,y)for z,y in coords}<=win:
                        found.append((j+1,g,(u-a)//P))
            assert 1<=len(found)<=2,(h,x,i,found)
            doubles+=len(found)==2
            if details:print("height",h,"origin",x,"role",i,"witnesses",found)
            total+=1
    assert (total,doubles)==((50,5)if h==7 else (84,0))
    print("PASS",total,"classes of true sevens;",doubles,"have two witnesses.")

def reply(board,black,height=8):
    """One legal reply to black (x,y) on a seven- or eight-row strip.
    board is a dict mapping occupied points to 'B' or 'W'. It is not modified.
    Requires a position following this strategy, or any board already
    satisfying the invariant. No finite bound on column indices is imposed.
    """
    h=height;P=PERIOD[h];x,y=black
    if black in board or not 0<=y<h:raise ValueError("illegal black move")
    entry=lookup(h).get((x%P,y))
    if entry:
        j,name,orig=entry
        k=LAYOUT[h][j][0]
        coords=translate(h,j,(x-orig)//P)
        p={a:board.get(cell,".")for a,cell in coords.items()}
        if not valid(k,p):raise ValueError("the local position violates the invariant")
        white=next(options(k,p,name))
        if white is not None:return coords[white]
    for a in count(0):
        point=(a,0)
        if point!=black and point not in board:return point

def stress(h):
    rng=random.Random(713)
    for _ in range(20):
        pool=[(x,y)for x in range(-42,43)for y in range(h)]
        rng.shuffle(pool)
        board={}
        for x in pool:
            if x in board:continue
            w=reply(board,x,h);assert w!=x and w not in board and 0<=w[1]<h
            board[x]="B";board[w]="W"
        for x in range(-48,43):
            for g in all_sevens(x,h):
                assert not all(board.get(z)=="B"for z in g)
    print("PASS height",h,"20 mixed-play examples (illustrative only).")

# A compact verification of the auxiliary k=9 construction on the plane.
# Key, then parameter: H (y,x), V (x,y), D+ (y-x,x), D- (x+y,x).
START=[[0,0,1,1,2,2,3,3],[2,4,0,0,0,1,2,1],[3,5,5,5,7,1,4,3],[1,4,5,6,6,7,7,7]]
def nine():
    used=set()
    dirs=((1,0),(0,1),(1,1),(1,-1))
    for i,row in enumerate(START):
        dx,dy=dirs[i]
        for t,param in enumerate(row):
            x,y=((param,t),(t,param),(param,t+param),(param,t-param))[i]
            for j in range(2):
                a=((x+j*dx)%8,(y+j*dy)%8)
                assert a not in used
                used.add(a)
    assert len(used)==64
    for i,(dx,dy)in enumerate(dirs):
        for x,y in product(range(8),repeat=2):
            t=(y,x,y-x,y+x)[i]%8
            assert sum(((y if i==1 else x)+s)%8==START[i][t]for s in range(8))==1
    print("PASS k=9, 32 directed pairs, 64 residues, 256 types of nine.")
    for k in range(3,9):
        n=155
        demand=(k+2*(k-1))*(n-k+1)+(k-1)*n
        assert 2*demand>k*n*(k-1)
    print("PASS for the k x 155 obstruction at k=3,...,8.")

def manifest():
    root=Path(__file__).resolve().parent
    entries=(root/"SHA256SUMS").read_text(encoding="ascii").splitlines()
    assert len(entries)>20
    for entry in entries:
        h,n=entry.split("  ",1)
        assert Path(n).name==n and hashlib.sha256((root/n).read_bytes()).hexdigest()==h,n
    print("PASS SHA-256",len(entries),"entries")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not use -O")
    ap=argparse.ArgumentParser()
    ap.add_argument("--details",action="store_true")
    ap.add_argument("--hash",action="store_true")
    op=ap.parse_args()
    if op.hash:manifest()
    nine(); lower()
    for k in RULES:test_local(k)
    for h in (7,8):geometry(h,op.details);stress(h)


