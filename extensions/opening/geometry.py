"""Rebuild the actual high-27 positions and the two end blocks."""
import hashlib
from itertools import product
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
def ordinary(h):
    goals=[]
    for x,y in product(range(4),range(h)):
        for dx,dy,n in ((1,0,4),(1,1,4),(1,-1,4),(0,1,7)):
            pts=frozenset((x+k*dx,y+k*dy) for k in range(n))
            if all(0<=i<4 and 0<=j<h for i,j in pts):goals.append(pts)
    return goals

def endblock(lo,n,low,flip):
    goals={frozenset((x,y+lo) for x,y in g) for g in ordinary(n)}
    parts=[[(x,t) for t in range(4)] for x in range(4)]
    parts.extend([[(2,0),(1,1),(0,2)],[(1,0),(2,1),(3,2)],[(1,0),(0,1)]])
    for part in parts:
        goals.add(frozenset((3-x if flip else x,lo+(n-1-t if low else t)) for x,t in part))
    return goals

def geometry(h,a,m,l,r):
    left=endblock(0,a,True,l);right=endblock(a+m,h-a-m,False,r)
    central=set()
    for g in ordinary(h):
        if any(e<=g for e in left|right):continue
        e=frozenset((x,y) for x,y in g if a<=y<a+m)
        if not e:raise ValueError('uncovered line')
        central.add(e)
    return left,central,right

def canonical(n,goals):
    variants=[]
    for fx,fy in product((0,1),repeat=2):
        masks={sum(1<<(4*(n-1-y if fy else y)+(3-x if fx else x)) for x,y in g) for g in goals}
        variants.append(tuple(sorted(masks)))
    return min(variants)
def digest(family):
    return hashlib.sha256((' '.join(map(str,family))).encode('ascii')).hexdigest()[:20]

def verified_inputs():
    black1=(1,13);white1=(2,13);bags={};seen=set()
    evidence=json.loads((HERE/'responses.json').read_text())
    for black2,cfg in evidence:
        black2=tuple(black2);m,a,l,r,v=cfg
        if black2 in seen or black2 in (black1,white1):raise ValueError('illegal second move')
        if not (0<=black2[0]<4 and 0<=black2[1]<27 and 0<=v<4*m and 4<=a<=13 and 4<=27-a-m<=13 and a<=13<a+m):raise ValueError('invalid cut')
        seen.add(black2);white2=(v%4,a+v//4)
        if white2 in (black1,black2,white1):raise ValueError('illegal response')
        bb={black1,black2};ww={white1,white2}
        for goals,lo,n in zip(geometry(27,a,m,l,r),(0,a,a+m),(a,m,27-a-m)):
            if not any(lo<=y<lo+n for x,y in bb):continue
            remaining=[frozenset((x,y-lo) for x,y in g-bb) for g in goals if not g&ww]
            if any(len(e)<2 for e in remaining):raise ValueError('immediate local win')
            rep=canonical(n,remaining);idx=digest(rep)
            if idx in bags and bags[idx]!=rep:raise ValueError('digest collision')
            bags[idx]=rep
    return seen,bags

