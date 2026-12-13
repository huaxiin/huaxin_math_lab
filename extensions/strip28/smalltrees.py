"""Generate compact Maker witnesses for the four-row obstructions.
Not imported by the game verifier. Run this file to reconstruct the advice.
"""
from four import *
from pathlib import Path
from functools import cache
import sys

ROOT=Path(__file__).resolve().parent

@cache
def smallest(g):
    if any(e.bit_count()<=1 for e in g):return (0,0)
    a=reduce(or_,g)
    best=(10**9,0)
    for b in bits(a):
        children=[tuple(sorted(e&~b for e in g if not e&w))for w in bits(a^b)]
        if any(safe(h)for h in children):continue
        k=1
        for h in children:
            k+=smallest(h)[0]
            if k>=best[0]:break
        best=min(best,(k,b))
    need(best[1]!=0,'no winning move')
    return best

def strategy(g,root=1):
    count,b=smallest(g)
    if not b:return []
    moves=[16*root+(b.bit_length()-1)]
    a=reduce(or_,g)
    for w in bits(a^b):
        child=tuple(sorted(e&~b for e in g if not e&w))
        moves+=strategy(child,17*root+w.bit_length())
    need(len(moves)==count)
    return moves

def generate():
    codes,s=active()
    _,B=antichain(codes)
    out=[]
    for v in B:
        moves=strategy(front(v))
        out.append([*v[0],v[1],*moves])
        print(v,len(moves),flush=True)
    payload=''.join(' '.join(map(str,l))+'\n' for l in out).encode('ascii')
    path=ROOT/'four.dat'
    if '--save' in sys.argv:path.write_bytes(payload)
    need(path.read_bytes()==payload,'advice differs')
    print('PASS',len(B),'witnesses,',sum(len(i)-5 for i in out),'moves',flush=True)
if __name__=='__main__':generate()

