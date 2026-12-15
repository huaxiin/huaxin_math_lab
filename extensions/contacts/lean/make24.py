"""Build the small 24-row proof from local moves. Only the output is used by Lean.
Each packet cites earlier claims. Lean checks their implication and reply coverage.
"""
import json,sys
from pathlib import Path
from functools import lru_cache
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
from band24 import goals,mask,live,move,reduce,cells,threats

def pack(*a):
    out=bytearray()
    for x in a:
        assert x>=0
        while x>=32:
            out.append(65+(x%32))
            x//=32
        out.append(x+33)
    return out

def emit():
    # Same target ORDER as Packet.band, with no trust in that agreement.
    G=[mask(*(4*y+i for i in range(4))) for y in range(24)]
    for d in [1,-1]:
        for y in range(21):
            G.append(mask(*(4*(y+(i if d>0 else 3-i))+i for i in range(4))))
    G+=[mask(*(x+4*(y+i) for i in range(7))) for y in range(18) for x in range(4)]
    G+=[mask(16*j+a,16*j+b) for j in range(6) for a,b in [(1,4),(8,13)]]
    assert len(G)==150 and set(G)==set(goals(24))
    records=[]
    claims=[]
    def add(g,b,kids):
        f=live(g); a=mask(*(i for i,e in enumerate(G) if e&f in g))
        assert set(e&f for i,e in enumerate(G) if a>>i&1)==set(g)
        h=move(g,b)
        gap=live(h)
        for e in h:
            if e.bit_count()<=1:gap&=e
        for k in kids:
            v=claims[k][0]
            assert all(any(u&e==u for u in h) for e in v),('inapplicable',len(records),b,k,h,v)
            gap&=live(v)
        assert not gap,('unanswered',len(records),b,cells(gap),kids)
        claims.append((g,1 if 0 in h else 1+max([1]+[claims[k][1] for k in kids])))
        records.append(pack(a,f,b,len(kids),*kids))
        return len(records)-1
    def wing(low):
        codes=json.loads((ROOT.parent/'wing_moves.json').read_text())
        def cell(i):return i^28 if low else i+64
        def node(g,b,kids):
            return add(tuple(mask(*(cell(i) for i in cells(e))) for e in g),cell(b),kids)
        @lru_cache(None)
        def visit(j,g):
            b,k=codes[j]
            h=reduce(move(g,b))
            ans=threats(h) or cells(live(h))
            return node(g,b,[visit(q,tuple(e for e in h if not e>>w&1)) for q,w in zip(k,ans)])
        a=move(goals(8),3)
        c=move(a,13,8)
        return node(a,13,[node(c,17,[visit(len(codes)-1,reduce(move(c,17,20)))])])
    below=wing(True)
    above=wing(False)
    def middle():
        g=tuple(e for e in goals(8) if e.bit_count()!=7 or e&0x11111111==e)
        g+=(mask(2,5,8),mask(20,25,30))
        def node(h,b,children):return add(tuple(e<<32 for e in h),b+32,children)
        lines={0:[(9,3),(10,11),(19,14),(28,)],
               16:[(9,3),(10,11),(15,0),(19,14),(21,18),(22,)],
               28:[(0,16),(9,3),(10,)]}
        def branch(h,seq):
            m,*w=seq[0]
            return node(h,m,[branch(move(h,m,w[0]),seq[1:])] if w else [])
        def visit(h,seq):
            if seq:
                m,w=seq[0];return node(h,m,[visit(move(h,m,w),seq[1:])])
            # The remaining 12 replies all leave the same fork on 16.
            return node(h,12,[branch(move(h,12,w),line) for w,line in lines.items()]
                        +[branch((mask(0,16),mask(16,28)),[(16,)])])
        return visit(g,[(4,1),(8,13),(24,29),(20,17),(5,2),(25,30),(6,7),(26,27)])
    top=add(tuple(e for e in move(G,31) if not e & ((1<<32)-1)),67,[above,middle()])
    add(G,31,[below,top])
    print(len(records),'claims',claims[-1][1],'moves')
    return pack(len(records))+b''.join(records)
if __name__=='__main__':
    (ROOT/'band24.dat').write_bytes(emit())
