"""Recheck the two-dimensional sharing theorem, no preexisting executable.
Run: python -B audit2d.py flex
  or python -B audit2d.py prove
Paths are relative to this file. Requires a C++17 compiler (default g++).
For the optional census append 'all'. The empty fallback has its own proof.
"""
import sys,os,subprocess,time,tempfile
from pathlib import Path
from itertools import combinations,product
from collections import Counter
from exchange import (K,OPEN,WALL,LOW,cleared,can,goal,family,cap,need,live,
                      A,B,B0,V,P,Tm,Tp,Z,bits,index)
from relay import R
from vertical_check import vertical,WIN,goalset,base

PUP=P[1]
PDOWN=P[0]<<16
TAG=1<<32
RISE=PUP|TAG
FALL=PDOWN|(TAG<<1)
KNOWN=(0,7)
ANSWER=(4,10)
def g32(m=1):
    # 0 both internal pairs are redundant; 1 only rising signal;
    # 2 both signals; 3 rising signal and hard other; 4 both hard.
    return family(OPEN+[(),(RISE,),(RISE,FALL),(RISE,PDOWN),(PUP,PDOWN)][m])
def relax(i,signals=False):
    # Full eight-column-chunk rule with one hard four replaced by a five.
    # i=0 or 2 means upper, i=3 lower. Only the lower option uses a marker.
    k=int(i!=3);p=V[i]<<(16*k)
    L=tuple(e for e in g32(1) if e!=p)+(vertical(i,3*k,5),)
    if signals:L+=(p|(TAG<<1),)
    return family(L)
class Replay:
    def __init__(self,name,folder):
        need(name in ('flex','prove'),'choose flex or prove')
        path=Path(__file__).resolve().parent
        exe=Path(folder)/('test.exe'if os.name=='nt'else'test')
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++17',str(path/(name+'.cpp')),'-o',str(exe)],check=True)
        self.p=subprocess.Popen([str(exe),'17','531'if name=='flex'else'3','4'],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        self.count=Counter();self.mem={}
    def check(self,g,z,why):
        g=family(g)
        self.count['tests']+=1
        if g and g[0]==0:
            need(z==0,why);return
        if g not in self.mem:
            print(len(g),8000000,*g,file=self.p.stdin,flush=True)
            u=list(map(int,self.p.stdout.readline().split()))
            need(len(u)==5 and u[0] in (0,1),(why,'unknown',u))
            self.count['solved']+=1;self.count['visits']+=u[1]
            if len(self.mem)>6500:self.mem.clear()
            self.mem[g]=u[0]
        need(self.mem[g]==z,(why,z,'got',self.mem[g]))
    def stop(self):
        self.p.stdin.close();need(self.p.wait()==0,'solver error')

def geo():
    # Tiles A*, B*, C, D. The reflected D can just retain its baseline.
    # Verify all y mod 8, x mod 16. The reflection z -> (23-x,4-y)
    # takes B* to A*, and C to D; the map below uses the same geometry.
    def places(x,y):
        k,r=divmod(x,16)
        if r in range(4):
            j,t=divmod(y,4);return (0,k,j),4*t+r
        if r in range(4,8):
            j,t=divmod(y-1,4);return (1,k,j),4*t+r-4
        if r<12:
            j,t=divmod(y,8);return (2,k,j),4*t+r-8
        j,t=divmod(4-y,8);return (3,k,j),4*t+15-r
    from relay import mirror
    boards=[mirror(B0,15),B0,goalset(WIN,False),goalset(WIN,False)]
    def secured(S):
        blocks={}
        for x,y in S:
            label,p=places(x,y)
            blocks[label]=blocks.get(label,0)|(1<<p)
        return any(e&v==e for label,v in blocks.items()for e in boards[label[0]])
    for u,v,total in [(1,0,128),(1,1,128),(1,-1,128),(0,1,86)]:
        W=sum(secured([(x+u*i,y+v*i)for i in range(7)])for x,y in product(range(16),range(8)))
        need(W==total,(u,v,W))
    # With both internal pairs absent, all remaining C4s are present.
    for y in range(8):
        for d in (-1,0,1):
            if not 0<=y+3*d<8:continue
            p=goal(*(x+4*(y+x*d)for x in range(4)))
            need(any(e&p==e for e in OPEN),'central four')
    for d,y in [(1,2),(-1,5)]:
        L=[(x,y+(x-8)*d)for x in range(3,15)]
        Bpart={(x,b)for x,b in L if x in ((4,5,6)if d>0 else(5,6,7))}
        T=[places(x,b)for x,b in Bpart]
        need({l for l,_ in T}=={(1,0,-1 if d>0 else 1)}and
             sum(1<<t for _,t in T)==(Tp if d>0 else Tm),'donor')
        for j in range(6):
            S=set(L[j:j+7])
            need((Bpart|{L[6]})<=S or set(L[5:9])<=S,'missing diagonal')
    # The 32 windows assigned to an eight-row group start at -3,..,4.
    for i in (0,2,3):
        g=tuple(p for p in relax(i) if p<TAG)
        lost=[]
        for x,y in product(range(4),range(-3,5)):
            r=goal(*(x+4*q for q in range(y,y+7)if 0<=q<8))
            if not any(p&r==p for p in g):lost.append((x,y))
        need(lost==[(i,-3 if i==3 else 4)],lost)
    print('PASS baseline 128+128+128+86, true diagonal cases, exact 31-window lists',flush=True)

def checkwarm(s):
    h=goalset(WIN,False)
    # Both orientations must keep an unconditional option before activation.
    for d in (0,28):
        for n in (1,2):
            s.check(cleared(h,[x^d for x in KNOWN[:n]],[x^d for x in ANSWER[:n]]),1,('prefix',d,n))
    # If one white stone has already removed the descending real requirements,
    # the internal pair PDOWN can be dropped. The D4 is retained.
    g=cleared(g32(1),KNOWN,ANSWER)
    replies=[-1,3,18,1,-1,8,1,-1,18,1,-1,3,11,18,11,3,18,24,24,20,24,24,24,24,-2,24,24,22,20,24,20,20]
    need(len(replies)==32,'table')
    for j,w in enumerate(replies):
        if j in KNOWN+ANSWER:
            need(w==-1,'occupied');continue
        if j==24:need(w==-2,'exception');continue
        need(w not in KNOWN+ANSWER and 0<=w<32 and j!=w,'reply')
        s.check(cleared(g,[j],[w]),1,('trigger',j,w))
    # With j=24, cell 29 is forced. One true seven interface: the extra
    # marker is necessary as well as sufficient by the bridge lemma.
    need(P[1]<<16 in OPEN,'outside pair')
    s.check(cleared(g,[24],[29]),0,'24 excludes all eight local V4s')
    # 8: a real move outside C cannot help. A reply on 13 already fails
    # internally. After any other reply Black takes 13 and forces a White
    # move outside C. The residual game on C must therefore stand alone.
    J=cleared(OPEN,KNOWN+(8,),ANSWER)
    s.check(J,0,'outside response to 8 fails')
    s.check(cleared(J,[],[13]),0,'direct response 13 fails')
    n=0
    for w in range(32):
        if w in KNOWN+ANSWER+(8,13):continue
        rem=cleared(J,[13],[w])
        s.check(rem,int(w==18),('unique landing',w))
        n+=1
    need(n==26 and cleared(J,[13],[18])==K,'residual game K')
    need(cap(A,goal(7))==0 and cap(B0,goal(3))==0 and cap(B0,Tp)==1,'outside forced')
    from relay import mirror
    need(cap(mirror(B0,15),goal(7))==0,'reflected outside forced')
    for i in (0,2,3):
        s.check(cleared(relax(i),KNOWN,ANSWER),1,('guarantee 31',i))
    # All real V7s including the last -3 start are safe by two independent signals.
    # The helper at y=-4 keeps R plus its marked T. No hard V4 is presumed there.
    U=cleared(relax(3,True),KNOWN,ANSWER)
    s.check(U,1,'two simultaneous signals')
    need(can(family(R+(goal(7,11,15)|Z,))),'vertical helper')
    need(can(family(B0+(Tp|Z,))),'diagonal helper')
    s.check(cleared(OPEN,KNOWN,ANSWER),1,'both external triples preblocked')
    print('PASS conditional 27 of 28, forced crossing on 8, 31 and two-signal 32',flush=True)

def more(s):
    # The other internal pair may be hard. Neither donor needs a prior stone.
    h=goalset(WIN,False)
    for direction in (0,28):
        for t in (3,11,15):
            for n in (1,2,3):
                b=[x^direction for x in (4,0,t)[:n]]
                w=[x^direction for x in (1,10,12)[:n]]
                s.check(cleared(h,b,w),1,('prefix',b,w))
    for t in (3,11,15):
        b=(4,0,t);w=(1,10,12)
        s.check(cleared(g32(4),b,w),0,('hard pair fails',t))
        s.check(cleared(g32(3),b,w),int(t!=15),('shared when ready',t))
        s.check(cleared(g32(3),b+(8,),w+(18,)),1,('after next 8',t))
    # At the two-turn exception, two genuinely different cuts in the vertical
    # direction may remove the strong obstruction.
    s.check(cleared(g32(2),KNOWN,ANSWER),0,'no descending preblock')
    # Check both local profiles for the response to the outside demand.
    from relay import mirror
    h=mirror(B0,15)
    need(cap(h,goal(11))==0 and cap(B0,goal(0))==0 and cap(B0,Tm)==1,'descending')
    print('PASS two cold cases before the next choice and three after 8',flush=True)

def sharp(s):
    # In retaining the outer commitments but only the TWO real internal
    # seven demands, the rising demand reduces to a black 13 (White is
    # forced outside after it). An open falling demand costs another marker.
    L=sorted(set(range(32))-{8,13,18})
    for r in (0,1,2):
        positive=[];total=immediate=0
        for a in combinations(L,r):
            for w in combinations([x for x in L if x not in a],r):
                total+=1
                G=cleared(OPEN,a+(8,13),w+(18,))
                # The classification can be restricted to the unique success
                # after the falling target is dropped entirely.
                if 0 in G:immediate+=1;continue
                sole=(a==(0,7)and w==(4,10))
                s.check(G,int(sole),('prepared',a,w))
                if sole:
                    positive.append((a,w))
                    # The unblocked other diagonal really changes the answer.
                    s.check(cleared(family(OPEN+(FALL,)),a+(8,13),w+(18,)),0,'other donor still needed')
        need(total==(1,812,142506)[r]and len(positive)==int(r==2),'census count')
        print('PASS census',r,'pairs of disjoint sets',total,'immediate',immediate,'successful',positive,flush=True)
def extra(s):
    # Adjacent groups may have overlapping B donors. Drop the two INNER requests
    # nearest the seam. The remaining donors of the two groups are disjoint.
    w=goalset(WIN,True)
    for i in (0,1):
        g=tuple(e for e in w if not e&(1<<(33-i)))
        for x in range(3):
            for n,t in [(3,1),(6,0)]:
                e=vertical(x,0 if i else 8-n,n)|(t<<34)
                s.check(family(g+(e,)),0,('one-sided cut',i,x,n))
    print('PASS no extra crossing V7 with the fixed 11 template, even with far-side markers only',flush=True)
def run():
    name=sys.argv[1]if len(sys.argv)>1 else 'flex'
    geo()
    if name=='geometry':return
    with tempfile.TemporaryDirectory()as d:
        s=Replay(name,d)
        try:
            checkwarm(s);more(s);extra(s)
            if 'all' in sys.argv[2:]:sharp(s)
        finally:s.stop()
    print('PASS',name,dict(s.count))
if __name__=='__main__':run()
