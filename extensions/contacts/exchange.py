"""One explicit two-dimensional handoff and the exact crossing cost afterwards.
Python 3.10+, pure standard library. No research solver is used here.
See audit2d.py for the 32-cell fallback and the two-round census.
"""
from functools import lru_cache
from itertools import product
from collections import Counter
from relay import can,family,goal,need,V,P,bits,index,moves,match,reply,mirror
from shared import A,B,B0,Tm,Tp,Z,cleared,cap
from vertical_check import base
LOW=65535
WALL=tuple(v<<(16*j)for j in (0,1)for v in V)
# All H4,D4 plus four outer D3s and two outer P's. The two inner P's
# are only shorthand for real sevens and are NOT imposed on this board.
OPEN=family(tuple(e for e in base(True)if e<(1<<32))+WALL)
# After B(upper donor) already blocked the descending triple:
# b0 w4, b7 w10, b8 w18, b13 w on a rising diagonal in B.
K=cleared(OPEN,[0,7,8,13],[4,10,18])
def singletons(g):
    return [e for e in g if e.bit_count()==1]
def child(g,b,w):
    return family(e&~b for e in g if not e&w)
def live(g):
    f=0
    for e in g:f|=e
    return f
def cost(b,w):
    return int(bool(b&LOW)!=bool(w&LOW))
def split(g):
    a=family(e for e in g if e<=LOW)
    b=family(e>>16 for e in g if not e&LOW)
    return a,b,tuple((e&LOW,e>>16)for e in g if e&LOW and e>>16)
@lru_cache(None)
def close(g):
    """0: independent assignment. 1: a single spare-vertex handoff.
    2: no shortcut used. Neither test returning true is needed for necessity."""
    a,b,k=split(g)
    if not can(a)or not can(b):return 2
    for flags in product((0,1),repeat=len(k)):
        left=family(a+tuple(x for (x,_),z in zip(k,flags)if not z))
        right=family(b+tuple(y for (_,y),z in zip(k,flags)if z))
        if can(left)and can(right):return 0
    if len(k)==1:
        x,y=k[0]
        if can(family(a+(x|Z,))) and can(family(b+(y|Z,))):return 1
    return 2

def produce(root,maxcost=2):
    """Find a small table. Recursion only uses the two sound sufficient tests.
    An exhausted depth is never counted as a negative theorem."""
    table={}
    def search(g,p,depth):
        z=close(g)
        if z<2 and z<=p:return True
        key=(g,p,depth)
        if key in table:return table[key]!=None
        if not depth or p<0 or (g and not g[0]):return False
        ans={}
        for b in moves(g):
            h=family(e&~b for e in g)
            if 0 in h:return False
            forced=singletons(h)
            if len(forced)>1:return False
            choices=[]
            for w in forced or bits(live(h)):
                q=p-cost(b,w)
                if q<0:continue
                d=tuple(e for e in h if not e&w)
                r=close(d)
                if r<2 and r>q:continue
                choices.append((r,p-q,w,d))
            for _,v,w,d in sorted(choices):
                if search(d,p-v,depth-1):
                    ans[b]=w
                    break
            else:
                table[key]=None
                return False
        table[key]=ans
        return True
    need(search(root,maxcost,7),'no upper certificate')
    return table

def verify(root,table,maxcost=2):
    """Reconstruct every Black choice from the goals. Only count actual replies.
    Ignored cells outside live(g) are harmless: treat them as a pass in the simulation."""
    seen=set();stats=Counter()
    def go(g,p,depth):
        need(p>=0 and all(e.bit_count()>=2 for e in g),'not safe')
        z=close(g)
        if z<2 and z<=p:stats[z]+=1;return
        key=(g,p,depth)
        if key in seen:return
        seen.add(key)
        need(key in table and table[key]!=None,'missing row')
        row=table[key];f=live(g)
        need(set(row)==set(bits(f)),'missed black choice')
        for b,w in row.items():
            need(w.bit_count()==1 and w&f and not w&b,'invalid white move')
            h=child(g,b,w)
            stats['explicit']+=1
            go(h,p-cost(b,w),depth-1)
    go(root,maxcost,7)
    print('PASS upper bound 2, rows',len(seen),'explicit replies',stats['explicit'],
          'independent stops',stats[0],'one-handoff stops',stats[1])
    return table[root,maxcost,7]

def force(g,path):
    """Verify claimed wins/threats after a Black turn. Last pair of threats is a fork."""
    for play in path:
        b,*w=play;b=1<<b
        if not b&live(g):return False
        h=family(e&~b for e in g)
        if 0 in h:return True
        if len(w)==0:return len(singletons(h))>=2
        if (1<<w[0])not in h:return False
        g=tuple(e for e in h if not e&(1<<w[0]))
    return False

def options(g,i):
    need((1<<i)&live(g),'black move unavailable')
    # j=32 represents any move outside the live position, including a pass.
    for j in [index(b)for b in bits(live(g)&~(1<<i))]+[32]:
        yield j,child(g,1<<i,1<<j)
def refutation(j,g):
    # State after Black 17, White j. All moves below are real moves on C.
    if j in (1,2,3,5,6,9):
        forced=(29,24);choose=20
        paths=[[(25,)],[(14,11),(12,15),(22,27),(23,)],
               [(14,11),(12,15),(23,26),(27,22),(30,25),(31,)]]
    elif j==14:
        forced=None;choose=1
        paths=[[(5,)],[(3,2),(11,)],[(6,11),(9,5),(12,3),(22,27),(29,24),(21,25),(23,)]]
    elif j==20:
        forced=(29,24);choose=28
        paths=[[(21,25),(26,23),(31,)],
               [(2,5),(3,1),(15,11),(12,14),(22,27),(25,)],
               [(2,5),(3,1),(15,11),(12,14),(23,26),(27,22),(31,)]]
    elif j in (12,15):
        return force(g,[(2,5),(1,3),(11,6),(20,14),(25,30),(29,)])
    else:
        return force(g,[(5,2),(1,9),(11,6),(14,20),(15,)])
    if forced:
        b,w=forced
        need(goal(b,w)in g,'pair forcing')
        g=cleared(g,[b],[w])
    return all(any(force(h,path)for path in paths)for t,h in options(g,choose))
def lower():
    n=0
    for j,g in options(K,17):
        if j==11:continue
        need(refutation(j,g),('first nonresponse',j))
        n+=1
    J=cleared(K,[17],[11])
    a,b,c=split(J)
    need(c==((goal(12),goal(6,11)),)and cap(a,c[0][0])==cap(b,c[0][1])==1,'bridge')
    # After Black 12 any response leaving the upper half untouched fails.
    Q=[(22,27),(29,24),(21,25),(23,)]
    for j,g in options(J,12):
        if 16<=j<32:continue
        need(force(g,Q),('second nonresponse',j))
    need(close(cleared(J,[12],[22]))==0,'legal second transfer')
    print('PASS lower bound 2, rejected',n,'alternatives including a pass. 17 -> 11 forced, 12 -> 22 works')

def donors():
    # When only one external cell is assigned, delete the other augmented goal.
    # The condition on the old B profile is genuinely asymmetric.
    need(can(cleared(B,[8],[13]))and can(cleared(B0,[8],[13])),'preblocked')
    h=family(B0+(Tm|Z,Tp|(Z<<1)))
    need(can(h),'double use')
    for q in (0,1,2,3):
        b=[16+i for i in range(2)if q>>i&1]
        w=[10-i for i in range(2)if q>>i&1]
        need(can(cleared(h,b,w)),('order of arrivals',q))
    need(can(mirror(B0,15)),'reflected donor')
    print('PASS either or both assignments to a fresh donor, either order')
def cold():
    # C local labels 0..15 below; 16..31 above.
    upper=None
    for t in (3,11,15):
        active=cleared(family(OPEN+(P[0]<<16,)),[4,0,t,8,13],[1,10,12,18])
        lo=[goal(2,5),goal(6,7),goal(9,14),goal(*sorted({3,11,15}-{t}))]
        need(sum(v.bit_count()for v in lo)==8 and sum(lo)==live(lo),'disjoint pairs')
        need(not live(lo)&goal(4,0,t,8,13,1,10,12),'pairs free')
        need(all(any(p&e==p for p in lo)for e in active if e&LOW),'lower rectangle')
        a=family(e>>16 for e in active if not e&LOW)
        if upper==None:upper=a
        need(upper==a and len(a)==12 and can(a),'upper rectangle')
    print('PASS three cold triggers, four disjoint pairs below, 12 safe targets above')
def main():
    need(len(K)==20 and live(K).bit_count()==25,'residual')
    lower()
    root=verify(K,produce(K))
    need(root[1<<17]==1<<11,'bad first crossing')
    donors();cold()
    print('PASS')
if __name__=='__main__':main()
