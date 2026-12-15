"""Classify all 256 choices of true internal vertical sevens after each opening.
Black starts on a physical square of W. See README and the note for the
assumptions on the exterior. No timeout counts as a negative result.
Usage: python -B attractor_check.py flex   or   python -B attractor_check.py prove
"""
from itertools import product
import sys,tempfile
from audit2d import (Replay, TAG, Tm,Tp, PUP, PDOWN,RISE,FALL,B0,Z,
                     cleared,vertical,base,goal,family,need,can,bits,index,cap)
from relay import mirror

H=tuple(e for e in base(True) if e<TAG)
V7=tuple(vertical(x,y,7) for x in range(4) for y in (0,1))
ALL=(1<<8)-1
BAD=(4,8,20,24)
GOOD=(1,4,8,1,-1,8,4,8,-1,4,8,1,8,8,4,8)
RESCUE={4:1,8:13,20:4,24:29} # PUP stays hard. Tm must be kept safe externally.
def mask(s):return goal(*map(int,s))
GOOD6=tuple(map(mask,('234567','023456','023457','123456','123457')))
LOSS=tuple(map(mask,('01','067','167')))
def G(v,contacts):
    return family(H+tuple(contacts)+tuple(e for k,e in enumerate(V7)if v>>k&1))
def flipped(v):return ((v&0x55)<<1)|((v&0xaa)>>1)
def permute(g):
    # vertical reflection in W, interchange the two abstract markers
    return family(sum(1<<(j^28 if j<32 else j^1)
                  for j in map(index,bits(e))) for e in g)
def geometry():
    need((PUP,PDOWN)==(goal(8,13),goal(17,20)),'P Q')
    need(len(H)==24,'base count')
    for c in ((PUP,PDOWN),(RISE,FALL),(PUP,)):
        for v in (0,ALL)+GOOD6+LOSS:
            rev=(PDOWN,) if c==(PUP,) else c
            need(permute(G(v,c))==G(flipped(v),rev),'reflection')
    n=0
    for v in range(256):
        a=(v&3).bit_count();d=(v>>6).bit_count()
        valid=(a<=1 and a+d<=2)
        need(valid==any(v&t==v for t in GOOD6),('sufficient',v))
        need((not valid)==any(v&t==t for t in LOSS),('necessary',v))
        n+=valid
    need(n==160,'valid subsets')
    need({b^28 for b in BAD}==set(BAD),'reflection of exceptional cells')
    print('PASS five maximal defendable sets / three minimal exclusions / 160 of 256, reflection',flush=True)
def donors():
    # The two exterior sets for the two actual diagonals are DISJOINT.
    # For rising and falling: A singleton, B singleton, B triple, W pair.
    def locate(x,y):
        i,u=divmod(x,4)
        if i==2:return (i,0),4*y+u
        j,t=divmod(y-i%2,4)
        return (i,j),4*t+u
    groups=[]
    for d,y,expected in (
        (1,2,{(0,-1):goal(7),(1,-1):Tp,(1,0):goal(3),(2,0):PUP}),
        (-1,5,{(0,2):goal(11),(1,2):goal(0),(1,1):Tm,(2,0):PDOWN})):
        e={}
        for x in range(3,10):
            a,t=locate(x,y+d*(x-8))
            e[a]=e.get(a,0)|(1<<t)
        need(e==expected,('actual seven',d,e))
        groups.append(set(e)-{(2,0)})
    need(groups[0].isdisjoint(groups[1]),'exteriors')
    need(cap(B0,Tm)==cap(B0,Tp)==1,'triple capacity')
    A=mirror(B0,15)
    for g,p in [(A,11),(A,7),(B0,0),(B0,3)]:
        need(cap(g,goal(p))==0,'singleton capacity')
    # White commits to an end after seeing Black; the other end may
    # still take one independent signal. Ensure all negative cases
    # include a reply at the fresh marker or entirely outside.
    Wp=(4,4,8,8,-1,8,-1,8,-1,4,8,-1,4,8,4,8)
    Wm=(1,-1,-1,13,1,-1,1,13,13,13,-1,1,13,-1,13,13)
    hist=[0,0,0,0]
    for b in range(16):
        r=0
        for k,(p,q,w) in enumerate(((Tp,Tm,Wp[b]),(Tm,Tp,Wm[b]))):
            h=family(B0+(p,))
            if w<0:
                need(not any(can(cleared(h,[b],[t]))for t in range(17)if t!=b),('impossible direction',b,k))
            else:
                need(w!=b and can(cleared(family(B0+(p,q|Z)),[b],[w])),('legal direction',b,k))
                r|=1<<k
        hist[r]+=1
        h=family(B0+(Tp,Tm))
        need(not any(can(cleared(h,[b],[t]))for t in range(17)if t!=b),('both',b))
    need(hist==[0,5,4,7],hist)
    print('PASS two true sevens, disjoint exteriors and 16 first moves on B: 5 up, 4 down, 7 either, 0 simultaneous',flush=True)
def openings(s):
    # In all comparisons a real White reply on W is enough for success.
    # For necessity, allow both extra markers to be used as White replies.
    for b in (4,8):
        for v in LOSS:
            g=G(v,(RISE,FALL))
            for w in range(35): # 0..31, 32/33 markers, 34 pass
                if w==b:continue
                s.check(cleared(g,[b],[w]),0,('exclude',b,v,w))
    print('PASS 204 rejections including both markers and passes, other openings by reflection',flush=True)
    for b,w in enumerate(GOOD):
        if b in BAD:
            need(w==-1,'exceptions')
            for v in GOOD6:
                s.check(cleared(G(v,(PUP,PDOWN)),[b],[1 if b==4 else 13]),1,('six',b,v))
        else:
            need(0<=w<32 and b!=w,('w',b,w))
            s.check(cleared(G(ALL,(PUP,PDOWN)),[b],[w]),1,('eight',b,w))
        print('PASS lower opening',b,flush=True)
    for b,w in RESCUE.items():
        need(b!=w,'rescue')
        s.check(cleared(G(ALL,(PUP,)),[b],[w]),1,('one side',b,w))
    print('PASS 28 full, four sharp exceptions, all 32 with one exterior promise',flush=True)
def run():
    name=sys.argv[1]if len(sys.argv)>1 else 'flex'
    geometry();donors()
    if name=='geometry':return
    with tempfile.TemporaryDirectory()as d:
        s=Replay(name,d)
        try:openings(s)
        finally:s.stop()
    print('PASS',name,dict(s.count))
if __name__=='__main__':run()
