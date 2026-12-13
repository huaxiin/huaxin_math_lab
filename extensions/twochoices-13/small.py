"""Small games checked exhaustively. Python 3.10+, standard library only."""
from functools import lru_cache
from itertools import combinations
from collections import Counter
from pathlib import Path
import json
import sys

def require(x):
    if not x:raise ValueError("Failed check")

def check_lists(goals,table,ordered=True):
    """Can these menus defend? Pass is allowed in the second model."""
    n=len(table)
    V=range(n)
    for x,lst in enumerate(table):
        require(x not in lst and len(lst)==len(set(lst)) and set(lst)<=set(V))
    lines=[sum(1<<q for q in g) for g in goals]
    @lru_cache(None)
    def play(black,white):
        for x in V:
            if ((black|white)>>x)&1:continue
            b=black|(1<<x)
            if any(b&r==r for r in lines):return False
            moves=[1<<y for y in table[x] if ((b|white)>>y)&1==0]
            if ordered:
                if not play(b,white|(moves[0] if moves else 0)):return False
            elif not any(play(b,white|r)for r in moves+[0]):
                return False
        return True
    return play(0,0),play.cache_info().currsize

def check_small():
    cases=[
        ([(0,1,4),(0,2,5),(0,3,6),(1,2,3)],[[3,6,5],[0,3,4],[0,3,5],[1,0,2],[0,1,6],[0,2,1],[1,0,2]],True),
        ([(0,2,5),(0,3,6),(1,2,3),(4,5,6)],[[3,6],[2,3],[1,5],[0,1],[5,6],[2,4],[0,4]],False)
    ]
    for goals,table,ordered in cases:
        require(all(len(set(g)&set(f))<=1 for g,f in combinations(goals,2)))
        require(len(set().union(*goals))<2*len(goals))
        answer,visited=check_lists(goals,table,ordered)
        print('small',len(goals),'lines, ordered',ordered,'defensible',answer,'states',visited)
        require(answer)

def tile(h):
    return ([tuple(4*r+j for j in range(4))for r in range(h)] +
        [tuple(4*(r+t)+(t if b else 3-t) for t in range(4))for r in range(h-3) for b in (0,1)]+
        [tuple(4*(r+t)+j for t in range(7))for r in range(h-6)for j in range(4)])

def check_pairing(V,goals,pairs):
    p=[x for e in pairs for x in e]
    require(len(p)==len(set(p)) and set(p)<=set(V))
    for g in goals:require(any(x in g and y in g for x,y in pairs))

def t6():
    pairs=[(0,15),(1,2),(3,6),(4,5),(7,16),(8,23),(9,10),(11,20),(12,13),(14,19),(17,18),(21,22)]
    check_pairing(range(24),tile(6),pairs)
    print('T6 fixed pairing',len(pairs),'pairs')

def match_free(goals,free):
    # Each remaining goal needs two distinct sites. A site can be used once.
    slots=[set(g)&set(free) for g in goals for _ in range(2)]
    if len(slots)>len(free) or any(len(s)<2 for s in slots):return
    owner={}
    def insert(i,seen):
        for x in sorted(slots[i]):
            if x in seen:continue
            seen.add(x)
            if x not in owner or insert(owner[x],seen):
                owner[x]=i
                return True
        return False
    for i in sorted(range(len(slots)),key=lambda j:len(slots[j])):
        if not insert(i,set()):return
    p={i:x for x,i in owner.items()}
    return [[p[i],p[i+1]]for i in range(0,len(slots),2)]

def construct():
    V=set(range(28));G=tile(7)
    def reply(rem,Q):
        return sorted(rem,key=lambda x:(-sum(x in g for g in Q),x))
    plan=[]
    for x in sorted(V):
        for y in reply(V-{x},G):
            R=V-{x,y};Q=[g for g in G if y not in g];child=[]
            for z in sorted(R):
                for u in reply(R-{z},Q):
                    pairs=match_free([g for g in Q if u not in g],R-{z,u})
                    if pairs is not None:
                        child.append([z,u,pairs])
                        break
                else:break
            if len(child)==len(R):
                plan.append([x,y,child]);break
        else:raise ValueError(('opening',x))
    return plan
def verify_plan(plan):
    V=set(range(28));G=tile(7);seen=set();count=0
    for x,y,child in plan:
        require(x in V and x not in seen and y in V-{x})
        seen.add(x)
        R=V-{x,y};seen2=set()
        for z,u,pairs in child:
            require(z in R and z not in seen2 and u in R-{z})
            seen2.add(z)
            check_pairing(R-{z,u},[g for g in G if y not in g and u not in g],pairs)
            count+=1
        require(seen2==R)
    require(seen==V)
    print('T7 adaptive defence',len(plan),'openings,',count,'two-round leaves; all pairings passed')
if __name__=="__main__":
    check_small()
    t6()
    here=Path(__file__).resolve().parent
    path=here/'T7defence.json'
    if '--produce' in sys.argv:path.write_text(json.dumps(construct(),separators=(',',':'))+'\n',encoding='ascii')
    verify_plan(json.loads(path.read_text(encoding='ascii')))

