"""A fully coordinated 4-column C cannot retain ALL its hard diagonal pairs.
Python 3.10+ standard library. No solver, compilation, network or search.
Read wing_moves.json from this directory. x=0..3, y increases upwards.
The certificate gives Maker moves only. The verifier re-creates all goals,
all forced replies and every live alternative independently.
"""
import json
from functools import lru_cache
from collections import Counter
from pathlib import Path

def require(x,msg):
    if not x:raise ValueError(msg)
def bit(i):return 1<<i
def mask(*a):return sum(bit(i) for i in a)
def cells(t):return [i for i in range(t.bit_length()) if t>>i&1]
def goals(h):
    h4=[mask(*(4*(y+x*d)+x for x in range(4)))
        for y in range(h) for d in (0,1,-1) if 0<=y+3*d<h]
    v7=[mask(*(x+4*(y+t) for t in range(7))) for y in range(h-6) for x in range(4)]
    pairs=[mask(a+4*y,b+4*y) for y in range(0,h,4)
           for a,b in ((1,4),(8,13)) if b+4*y<4*h]
    return tuple(h4+v7+pairs)
def move(g,x,w=None):
    return tuple(sorted(set(e&~bit(x)for e in g if w is None or not e&bit(w))))
def live(g):
    u=0
    for e in g:u|=e
    return u
def threats(g):return sorted(e.bit_length()-1 for e in set(g) if e.bit_count()==1)
def reduce(g):
    return tuple(e for e in sorted(set(g)) if not any(t!=e and t&e==t for t in g))
def forced(g,plays):
    # Each pair explicitly names a forced white move. Last triple gives
    # TWO real threats, so one subsequent black move suffices.
    for i,(m,*w) in enumerate(plays):
        require(bit(m)&live(g),('illegal black',m))
        h=move(g,m)
        require(0 not in h and set(w)<=set(threats(h)),('false threat',m,w))
        if len(w)==2:
            require(w[0]!=w[1]and i+1==len(plays),'invalid fork')
            return None
        require(len(w)==1,'missing white move')
        g=move(g,m,w[0])
    return g

def wing():
    g=goals(8)
    require(len(g)==30,'wing goals')
    require(set(g)=={mask(*(i^28 for i in cells(e)))for e in g},'reflection')
    # White has just played outside after the initial Black 3.
    g=forced(move(g,3),[(13,8),(17,20)])
    codes=json.loads(Path(__file__).with_name('wing_moves.json').read_text(encoding='utf-8'))
    stats=Counter()
    @lru_cache(None)
    def walk(j,g):
        require(0<=j<len(codes),'code index')
        m,nxt=codes[j]
        require(0<=m<32 and bit(m)&live(g),('illegal black',j,m))
        h=reduce(move(g,m))
        singles=threats(h)
        if 0 in h or len(singles)>1:
            require(not nxt,('terminal',j))
            stats['ends']+=1
            return 1 if 0 in h else 2
        # If there is one threat, all other replies lose at once.
        # Otherwise we check ALL remaining live cells in increasing order.
        # A pass, including a move elsewhere, is weaker than any live
        # reply. Black can simulate a fictitious White move in that case.
        W=singles or cells(live(h))
        require(len(W)==len(nxt) and W,('reply count',j,len(W)))
        require(all(0<=r<j for r in nxt),'not acyclic')
        stats['forced' if singles else 'branches']+=1
        return 1+max(walk(r,tuple(e for e in h if not e&bit(w)))for w,r in zip(W,nxt))
    depth=walk(len(codes)-1,reduce(g))
    print('PASS wing after unanswered 3, then 13 and 17, records',len(codes),
          'states',walk.cache_info().currsize,dict(stats),'remaining black moves <=',depth)
    return 2+depth

def centre():
    # The wings start at physical rows -8 and 8. After the two wing
    # openings they contain Black at row -1 and row 8, in column 3.
    g=goals(24)
    anchors=mask(31,67)
    mid=((1<<32)-1)<<32
    select=tuple((e&mid)>>32 for e in g if e&(mid|anchors)==e
                 and (e.bit_count()!=7 or not e&anchors))
    extra={mask(2,5,8),mask(20,25,30)}
    require(set(select)==set(goals(8))|extra,('seam geometry',set(select)-set(goals(8))))
    # A smaller central family suffices: only column 0 needs vertical sevens.
    h=tuple(e for e in select if e.bit_count()!=7 or e&0x11111111==e)
    h=forced(h,[(4,1),(8,13),(24,29),(20,17),(5,2),(25,30),(6,7),(26,27)])
    lines={0:[(9,3),(10,11),(19,14),(28,16,22)],
           16:[(9,3),(10,11),(15,0),(19,14),(21,18),(22,23,28)],
           28:[(0,16),(9,3),(10,11,15)]}
    # Every cell that can affect the continuation plus one representative pass.
    W=cells(live(h)&~bit(12))+[32]
    longest=0
    for w in W:
        seq=lines.get(w,[(16,0,28)])
        require(forced(move(h,12,w),seq)is None,('no fork',w))
        longest=max(longest,len(seq))
    print('PASS two boundary diagonals, eight forced replies, Black 12,',len(W),
          'classes including moves outside, then verified forks')
    return 8+1+longest+1
if __name__=='__main__':
    a,b=wing(),centre()
    print('PASS on 24 rows, full freedom for White, <=',2+max(a,b),
          'black moves. This is a loss for the strengthened C tasks ONLY.')
