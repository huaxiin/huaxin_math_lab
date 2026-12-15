"""Shared protection of true diagonal sevens. Pure Python >=3.10.
Coordinates are zero based. A,B,C,D bands start at x=0,4,8,12 mod 16.
Their vertical tile origins are 4j,4j+1,4j,4j+1. Cell 4y+x grows upwards.

In the active C the two local preparation rounds must be within that tile.
All donors are fresh. Only the specified pair is released, not its companion.
This is a conditional strategy in a strengthened local game, not a plane win.
"""
from relay import (goal, bits, index, need, family, can, reply, pieces, V, P,
                   F, low, high, mirror, R, product, combinations)
import sys
A,B,_,_=pieces(1)
B0=family(P+F+low+V)
Z=1<<16
Tm,Tp=high
def cleared(g,black=(),white=()):
    b,w=goal(*black),goal(*white)
    need(not b&w,'duplicate')
    return family(e&~b for e in g if not e&w)
def cap(g,t):
    return 2 if can(family(g+(t,))) else int(can(family(g+(t|Z,))))
def local(x=1):
    return family(R+(V[x],))

def geometry():
    # All alignments and every actual 7, not just the illustrative alignments.
    def point(x,y):
        i,u=divmod(x,4);j,v=divmod(y-i%2,4)
        return i,j,4*v+u
    def cells(i,j,p):
        return {(i,j,index(q)) for q in bits(p)}
    for sign in [-1,1]:
        y=1 if sign<0 else 2
        child=[point(8+x,y+x*sign)for x in range(-5,4)]
        expected=([(0,1,11),(1,1,0),(1,0,13),(1,0,10),(1,0,7),
                   (2,0,4),(2,0,1),(2,-1,14),(2,-1,11)] if sign<0 else
                  [(0,-1,7),(1,-1,4),(1,-1,9),(1,-1,14),(1,0,3),
                   (2,0,8),(2,0,13),(2,1,2),(2,1,7)])
        need(child==expected,'coordinate list')
        # In C_0 remove exactly one pair. Replace it with the new landing
        # square and the cross-band goal anchored in B. All other tasks fixed.
        p,q=(4,1) if sign<0 else (8,13)
        land=child[7]
        ext=cells(1,0 if sign<0 else -1,Tm if sign<0 else Tp)|{(2,0,q)}
        board=(A,B0 if sign<0 else B,local(),mirror(local(),3))
        def hit(S,mode):
            if mode and (land in S or ext<=S):return True
            for i,j,k in S:
                for e in board[i%4]:
                    if i==2 and j==0 and e==goal(p,q):continue
                    if cells(i,j,e)<=S:return True
            return False
        gaps=[]
        for u,v in [(1,0),(1,1),(1,-1),(0,1)]:
            for a,b in product(range(2,12),range(-6,8)):
                S={point(a+u*k,b+v*k)for k in range(7)}
                if not {(2,0,p),(2,0,q)}<=S:continue
                if not hit(S,False):gaps.append(a)
                need(hit(S,True),'missed seven')
        need(gaps==(list(range(3,9))if sign<0 else list(range(3,8))),gaps)
        need(ext<=set(child[:7]) and ext<=set(child[1:8]),'two sevens')
        need(land in child[5:9] and land not in child[:7],'landing')
        print('sign',sign,'originally uncovered starts after deletion',gaps,'restored all')
    # More than one activation: in an earlier proof based on a pair
    # P that is subsequently released, the 4+3 splits are covered anew.
    # A landing square, or the 4-cell mixed target T+q, stays guaranteed
    # regardless of whether any other pair happens to be released.

def profiles():
    need(cap(A,1<<11)==cap(A,1<<7)==0,'A')
    for g,want in [(B,[0,0,0,1]),(B0,[0,0,1,1])]:
        need(can(g),'donor')
        val=[cap(g,m)for m in (1,8,Tm,Tp)]
        need(val==want,(val,want))
        print('B' if g==B else 'B0','capacities 0,3,T-,T+',val)
    # One auxiliary vertex on each task, not a shared one.
    both=family(B0+(Tm|Z,Tp|(Z<<1)))
    need(can(both),'simultaneous offers')
    for a,w in [(16,10),(17,9)]:
        need(can(cleared(both,[a],[w])),(a,w))
    # Keeping every V4 plus either short end of any column is impossible
    # with both offers in this particular 4x4 board.
    for x,i in product(range(4),range(2)):
        t=goal(x+4*i,x+4*i+4,x+4*i+8)
        need(not can(family(both+(t,))),(x,i))
    print('PASS simultaneous offers and all eight extra vertical triples')

def timing():
    # Necessity via the single-interface lemma proved in the text.
    # Use only the first true 7, the opposite pair, H/D, the four D3s,
    # NO vertical requirement in C. Test all first local b,w excluding
    # both protected endpoints, then b=8,w=18. Cell 16 is a marker.
    S=family(F+low+high+[P[0],P[1]|Z])
    need(not can(cleared(S,[8])),'zero preparations')
    n=0
    for b,w in product(range(16),repeat=2):
        if b in (8,13) or w in (8,13) or b==w:continue
        need(not can(cleared(S,[b,8],[w])),('one preparation',b,w))
        n+=1
    need(n==182,'one round count')
    # Removing all marker requirements only makes the game easier. If
    # the preparatory reply is outside C, the following already loses.
    need(not can(cleared(family(F+low+high+[P[0]]),[8])),'outside reply')
    need(mirror(family(F+low+high+[P[0]]),12)==family(F+low+high+[P[1]]),'reflection')
    print('PASS no zero/one local preparation, checked',n,'ordered cases and reflection')

def prep():
    # If the opponent deviates before activation, the unmodified R+V1 is
    # still safe after either prefix. Other tiles can be played in any order.
    for sign in [1,-1]:
        r=0 if sign>0 else 12
        g=local()
        need(can(g)and mirror(g,12)==g,'normal C')
        b=[];w=[]
        for u,v in [(0,1),(2,5)]:
            b.append(u^r);w.append(v^r)
            need(can(cleared(g,b,w)),('safe prefix',b,w))
        p=8^r;q=13^r;t=2^r
        need(can(cleared(g,[],[t])),'neighbour')
        G=family(e for e in g if e!=goal(p,q))
        H=cleared(G,b+[p],w)
        pairs=[goal(a^r,d^r)for a,d in [(7,10),(9,11),(4,14),(12,15),(3,6)]]
        need(sum(pairs)+goal(*b,*w,p,q)==65535,'partition')
        need(len({index(z)for m in pairs for z in bits(m)})==10,'disjoint')
        # Residual targets may include q. None of our five pairs uses q.
        need(all(any(m&e==m for m in pairs)for e in H),'residual pairing')
        donor=B if sign>0 else B0
        gB=family(donor+((Tp if sign>0 else Tm)|Z,))
        # Real cell q now acts as cell 16 on the donor board.
        need(can(gB),'recipient')
        need(can(cleared(gB,[16],[9 if sign>0 else 10])),'response to exported cell')
        print('sign',sign,'prefix',list(zip(b,w)),'then',p,'-> adjacent',t,
              'export',q,'-> B',9 if sign>0 else 10,'remaining pairs OK')

def refute():
    # Real normal-play coordinates encoded as tile number times 16 plus cell.
    # 0 A+1, 1 B+1, 2 B0 (original B at index 0), 3 C0, 4 outside.
    # This test uses ONLY ONE true seven in addition to local commitments.
    def pt(i,k):return 16*i+k
    def goals(i,g):return [{pt(i,index(x))for x in bits(m)}for m in g]
    T=goals(0,A)+goals(1,B)+goals(2,B)
    T.append({11,16,45,42,39,52,49})
    def forced(g,b,w,seq):
        b=b.copy();w=w.copy()
        for step in seq:
            z,*r=step
            need(z not in b|w,('unavailable',step))
            b.add(z)
            threats={next(iter(e-b))for e in g if not e&w and len(e-b)==1}
            need(len(r)==len(set(r)) and set(r)<=threats,(step,threats))
            if len(r)==2:
                need(step==seq[-1],'fork must be last')
                return True
            need(len(r)==1,'force exactly one')
            w.update(r)
        return b,w
    def attack(b,w):
        # Each free response in a different tile is explicitly included.
        b,w=forced(T,b,w,[(11,14)])
        b.add(16)
        for v in (set(range(64))-b-w)|{80}:
            if not 16<=v<32:
                forced(T,b,w|{v},[(20,17),(24,28,29)])
                continue
            b1=b|{38}
            for u in (set(range(64))-b1-w-{v})|{81}:
                if u not in {33,36,43}:seq=[(33,36,43)]
                elif u==36:seq=[(40,45),(34,37),(42,46),(43,33,41)]
                else:seq=[(45,40),(37,41),(39,36),(42,49),(46,34),(47,32,44)]
                forced(T,b1,w|{v,u},seq)
    attack({52},{78}) # 4, w lower 14. No internal goal of C was used.
    print('PASS first 4 -> lower 14 refuted, no C tasks needed')
    # The same attack after 8 -> upper 2, then black 4. If White visits
    # an external donor, keep attacking C instead (one reserve at 80).
    G=T+goals(3,F+low+high)
    b={56,52};w={66}
    for u in (set(range(64))-b)|{80}:
        if 48<=u<64 and u!=49:attack(b,w|{u})
        else:forced(G,b,w|{u},[(53,50),(55,54),(57,62),(58,59,61)])
    print('PASS first 8 -> upper 2 refuted under R without either pair or any V')
if __name__=='__main__':
    geometry();refute();profiles();timing();prep()
    print('PASS')
