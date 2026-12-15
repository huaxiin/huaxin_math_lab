"""Explicit 4x4 transverse relay, local minimax and actual independent 7-run test.
Python >=3.10, standard library only. X increases right, Y increases up.
Bit number = 4*y+x, exactly as in the diagrams.
"""
from itertools import product,combinations
from functools import lru_cache,cache
from collections import defaultdict,Counter

def need(v,why):
    if not v:raise ArithmeticError(why)
def bits(x):
    while x:yield x&-x;x&=x-1
def index(b):
    return b.bit_length()-1
def goal(*a):
    return sum(1<<n for n in a)
def family(a):
    H=[]
    for e in sorted(set(a)):
        if not any(e&m==m for m in H):H.append(e)
    return tuple(H)
P=[goal(1,4),goal(8,13)]
F=[goal(*range(k,k+4))for k in range(0,16,4)]+[goal(0,5,10,15),goal(3,6,9,12)]
low=[goal(2,5,8),goal(1,6,11)]
high=[goal(7,10,13),goal(4,9,14)]
V=[goal(x,x+4,x+8,x+12)for x in range(4)]
R=family(P+F+low+high)
U=family(P+F+high+[V[0],goal(1,5,9),V[2],V[3]])
def mirror(G,j):return family(sum(1<<(index(b)^j)for b in bits(e))for e in G)
def pieces(x=1):
    need(x in (1,3),x)
    C=family(R+(V[x],))
    return (mirror(U,3),mirror(U,12),C,mirror(C,3))
def moves(G):
    val=Counter()
    for g in G:
        for b in bits(g):val[b]+=1<<(7-g.bit_count())
    return sorted(val,key=lambda z:(-val[z],z))
def reply(G,b,d=None):
    H=family(e&~b for e in G)
    if 0 in H:return 0
    S=[q for q in H if q.bit_count()==1]
    if len(S)>1:return 0
    for w in S or moves(H):
        if can(tuple(e for e in H if not e&w),d):return w
    return 0
@cache
def can(G,d=None):
    if not G:return True
    if G[0]==0:return False
    if d==0:return match(G)!=None
    return all(reply(G,b,None if d==None else d-1)for b in moves(G))
@cache
def match(G):
    if not G:return ()
    if min(map(int.bit_count,G))<2:return None
    e=min(G,key=int.bit_count)
    for i,j in combinations(bits(e),2):
        p=i|j
        Y=match(family(m&~p for m in G if m&p!=p))
        if Y!=None:return (p,)+Y
    return None
def deadline(g):
    need(can(g),g)
    for d in range(9):
        if can(g,d):return d
    raise ValueError(g)

def geometry(x=1):
    W=pieces(x);starts=[0,1,0,1]
    def hit(S):
        blocks=defaultdict(int)
        for a,b in S:
            j,r=divmod(a,4)
            i,t=divmod(b-starts[j%4],4)
            blocks[j,i]|=1<<(4*t+r)
        return any(any(m&z==m for m in W[j%4])for (j,i),z in blocks.items())
    for i in range(4):
        T=[];L=[];Q=[]
        for d,t in product((-1,0,1),range(4)):
            K=[(4*i+j,starts[i]+t+j*d)for j in range(4)]
            if not hit(K):T.append((d,t))
            if hit(K[:2]):L.append((d,t))
            if hit(K[2:]):Q.append((d,t))
        print('ABCD'[i],'local missing',T,'left',L,'right',Q)
        if i>=2:need(not T,'relay gap')
        if i==1:need(T==[(-1,0),(1,1)] and not Q,'B profile')
        if i==2:need(L==[(-1,1),(1,2)],'left requests')
    counts=[]
    for u,v in ((1,0),(0,1),(1,1),(1,-1)):
        lost=[(a,b)for a,b in product(range(16),range(4))if not hit([(a+j*u,b+j*v)for j in range(7)])]
        counts.append(len(lost))
        if not u:
            need(set(lost)=={(a,b)for a in range(8,16)if a not in (8+x,15-x)for b in range(4)},'vertical phases')
    print('MISSING H,V,+,-',counts)
    need(counts==[0,24,0,0],counts)

def run():
    need(len(R)==12 and len(U)==14,'definitions')
    for key,G in [('U',U),('C',R),('C2',family(R+(V[1],))),('C4',family(R+(V[3],)))]:
        d=deadline(G);print(key,'deadline',d)
        print('first replies to 0..15',*[index(reply(G,1<<p,d-1))for p in range(16)])
    # At the originally specified U no extra protected pair or missing triple can be added.
    side={goal(4*y+x,4*(y+d)+x+1)for y,d,x in product(range(4),(-1,0,1),(0,2))if 0<=y+d<4}
    need(len(side)==20,'pairs')
    for m in (side-set(P))|set(low):need(not can(family(U+(m,))),('extra U',m))
    for k in range(16):
        G=family(R+tuple(V[j]for j in range(4)if k>>j&1))
        need(can(G)==(k in (0,2,8)),('vertical case',k))
    for x in (1,3):
        for u in (0,1):
            need(not can(family(R+(goal(x+4*u,x+4*u+4,x+4*u+8),))),('V3',x,u))
    for x in (1,3):geometry(x)
    print('PASS 16 vertical subsets, 4 triple tests, 20 U extensions and both 16x4 periods')
if __name__=='__main__':run()
