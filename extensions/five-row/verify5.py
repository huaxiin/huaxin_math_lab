"""Replay finite black wins without importing the search code. Python 3.10+."""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
from itertools import product
import json

HERE = Path(__file__).resolve().parent

def require(p):
    if not p: raise ValueError("invalid certificate")

# Numbers exactly match extensions/one-row/Jagged.lean, cell 0 is the tooth.
edges = [{0,2,6},{0,3,8},{2,5},{3,6,9},{2,7,12},{1,5,9},{3,7,11,15,19},{4,8,12,16}]
for row,step in product(range(5),(-1,0,1)):
    line = {1+c+4*(row+step*c) for c in range(4)}
    if min(line)>=1 and max(line)<=20:edges.append(line)
require(len(edges)==17)
local = set(range(21))

def replay(data):
    nodes,roots = data['nodes'],data['roots']
    seen=set()
    @lru_cache(None)
    def visit(idx,black):
        require(type(idx)==int and 0<=idx<len(nodes))
        seen.add(idx)
        x,*kids=nodes[idx]
        require(type(x)==int and x in local-black)
        black=black|{x}
        if not kids:
            require(any(E<=black for E in edges))
            return frozenset({x}),1
        require(all(type(k)==int and 0<=k<idx for k in kids))
        branches=[visit(k,black) for k in kids]
        supports=[s for s,_ in branches]
        # The next white stone, anywhere on a larger board, avoids at least one support.
        require(not frozenset.intersection(*supports))
        s=frozenset({x}).union(*supports)
        return s,1+max(h for _,h in branches)
    groups=defaultdict(list)
    depths=[]
    for b,j in roots:
        require(type(b)==int and b in local)
        s,d=visit(j,frozenset({b}))
        groups[b].append(s)
        depths.append(d)
    require(len(seen)==len(nodes))
    # Every legal first reply outside any one support is refuted.
    keep={b:sorted(frozenset.intersection(*fam)) for b,fam in sorted(groups.items())}
    return keep,max(depths)

def main():
    data=json.loads((HERE/'attacks5.json').read_text(encoding='utf8'))
    keep,d=replay(data)
    m=sum(map(len,keep.values()))
    require(len(keep)==19 and m==92 and keep[3]==[2] and keep[6]==[2])
    count=19*56-m
    print("PASS",len(data['roots']),"root attacks;",len(data['nodes']),"nodes; max additional black moves",d)
    print("J14 excluded",count,"out of",19*56,"replies on these 19 openings")
    print("For h >= 5 at least 76*h - 92 replies are excluded.")
    print("Remaining candidates, not certified defenses:")
    for b,ws in keep.items():print(b,"->",*ws)
    return keep

if __name__=="__main__":main()
