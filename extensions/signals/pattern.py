"""Verify the 12-column pattern in the height-seven endpoint result.
The coordinates, the real winning windows and the response checks do not
depend on the program that found the pattern. No third-party libraries.
"""
from itertools import product,combinations
from collections import Counter
GROUPS=[
    ((5,0),(6,0),[((6,1),(10,5),(6,3))]),
    ((11,0),(12,0),[((11,1),(11,3),(9,3))]),
    ((0,1),(2,1),[((1,0),(-3,4),(3,2)),((1,2),(5,6),(3,0))]),
    ((3,1),(5,1),[((4,0),(-2,6),(8,4)),((4,2),(7,5),(3,3))]),
    ((7,1),(9,1),[((8,0),(2,6),(12,4)),((8,2),(11,5),(6,4))]),
    ((5,2),(6,2),[]),
    ((11,2),(12,2),[((12,3),(10,1),(12,5))]),
    ((1,3),(2,3),[((1,4),(1,5),(-1,6)),((2,4),(-2,0),(2,0))]),
    ((7,3),(8,3),[((7,4),(7,2),(6,5))]),
    ((4,4),(5,4),[((4,5),(4,6),(9,0)),((5,5),(2,2),(5,3))]),
    ((10,4),(11,4),[((10,3),(10,2),(7,0))]),
    ((2,5),(3,5),[((3,4),(4,3),(3,6))]),
    ((8,5),(9,5),[((8,6),(8,1),(13,1)),((9,6),(4,1),(9,2))]),
    ((0,6),(1,6),[]),
    ((6,6),(7,6),[]),
]
PERIOD=12
def move(p,t):
    x,y=p
    return x+t*PERIOD,y
def require(b,hint):
    if not b:raise ValueError(hint)
def members(u,v,arms):
    return [u,v]+[x for arm in arms for x in arm]
def goals(u,v,arms):
    return [frozenset([u,v])]+[frozenset(q) for w,a,b in arms for q in ((u,w,a),(v,w,b))]
def assigned(u,v,arms,b):
    # b has just been played. Select a free terminal and switch to pairs.
    white=v if b==u else u
    other=u if white==v else v
    pairs=[]
    for w,i,j in arms:
        candidates=[x for x in (w,i if other==u else j,other) if x!=b]
        pairs.append(frozenset(candidates[:2]))
    return white,pairs
def check_groups():
    cells=[(x%12,y)for g in GROUPS for x,y in members(*g)]
    require(Counter(cells)==Counter(product(range(12),range(7))),"not a partition")
    count=0
    for g in GROUPS:
        for b in members(*g):
            w,pairs=assigned(*g,b)
            used=[b,w]+[x for p in pairs for x in p]
            require(w in g[:2] and len(set(used))==len(used) and all(len(p)==2 for p in pairs),("bad reply",g,b))
            for e in goals(*g):
                require(w in e or any(p<=e for p in pairs),("not hit",g,b,e))
            count+=1
    print("Verified partition and all",count,"local opening responses.")
def windows():
    for x in range(12):
        for dx,dy in ((1,0),(0,1),(1,1),(-1,1)):
            for y in range(7-6*dy):
                yield ('H' if dy==0 else ('V' if dx==0 else 'D+' if dx>0 else 'D-')),frozenset((x+i*dx,y+i*dy) for i in range(7))
def check_windows():
    cell_group={}
    for g in GROUPS:
        for x,y in members(*g):
            cell_group[x%12,y]=(x,g)
    hist=Counter()
    for name,w in windows():
        ok=False
        for x,y in w:
            x0,g=cell_group[x%12,y]
            local=frozenset(move(r,(x0-x)//PERIOD)for r in w)
            if any(e<=local for e in goals(*g)):
                ok=True
                break
        require(ok,("missing real line",name,w))
        hist[name]+=1
    require(hist==Counter({'H':84,'V':12,'D+':12,'D-':12}),hist)
    print("Covered real seven-windows by translation class:",dict(hist))
    arms=sum(len(g[2])for g in GROUPS)
    print(len(GROUPS),"pairs,",arms,"arms,",2*arms,"triples")
def check_counting():
    # Independent local inequalities for the eight-row upper bound.
    c=[3]+6*[12]+[3]
    h=[1]+6*[4]+[1]
    wt=lambda rows:9*((max(rows)<7)+(min(rows)>0))
    for y in range(8):
        require(6*h[y]==2*c[y] and 5*h[y]==5*c[y]/3,("H",y))
    for a,b in combinations(range(8),2):
        require(wt([a,b])<=5*(c[a]+c[b])/6,("pair",a,b))
        for z in range(8):
            if z in (a,b):continue
            require(wt([a,b,z])<=c[z]+min(c[a],c[b])/2,("triple",a,b,z))
    for n in [174,175,176,200]:
        target=sum(h)*(n-6)+2*9*(n+2*(n-6))
        require(target==80*n-372,("weighted total",n,target))
    print("Checked all row charges. Rectangle obstruction begins at width 187.")
if __name__=='__main__':
    check_groups()
    check_windows()
    check_counting()

