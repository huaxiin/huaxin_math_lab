"""Sharp adaptive counts for the assigned 32 windows, and a one-marker game.
Requires Python 3.10+ and g++ with C++17; uses no prebuilt binary or network.
Commands: python -B adaptive.py geometry | flex | prove
See also attractor_check.py, vertical_check.py, and the accompanying note.
"""
from pathlib import Path
import itertools,sys,tempfile
from attractor_check import (Replay,G,V7,ALL,BAD,GOOD,mask,permute,goal,need,
                            PUP,PDOWN,RISE,FALL,cleared,vertical,family)
PAIR=(PUP,PDOWN)
SOFT=(RISE,FALL)
# Each row gives a first physical reply and a profile after b=0..15.
# For b=16..31 reflect the entire position, including both vertical halves.
TABLE=[
(8,'41042114'),(4,'41141114'),(8,'41042114'),(13,'14040314'),
(1,'04234400'),(8,'41042114'),(4,'41041124'),(13,'14040314'),
(13,'04140314'),(4,'41141114'),(13,'04140314'),(1,'14240114'),
(8,'41042114'),(8,'41042114'),(4,'42041114'),(13,'04140314')]
def prof(a):
    r=tuple(map(int,a))
    need(len(r)==8 and all(0<=x<=4 for x in r),('profile',a))
    return r
def board(a,contacts):
    return family(G(0,contacts)+tuple(vertical(i%4,0 if i<4 else t,8-t)
            for i,t in enumerate(a) if t))
def covered(g):
    # True vertical windows with start -3..4. Only the part in W is assigned.
    return {(x,y) for x,y in itertools.product(range(4),range(-3,5))
            if any(e&r==e for r in [goal(*(4*t+x for t in range(y,y+7)if 0<=t<8))] for e in g)}
def rows():
    for b in range(32):
        k=28 if b>=16 else 0
        w,a=TABLE[b^k];a=prof(a);w^=k
        if k:
            need(permute(board(a,PAIR))==board(a[4:]+a[:4],PAIR),'reflection')
            a=a[4:]+a[:4]
        y={(x,t)for x in range(4)for t in range(1-a[x],1+a[x+4])}
        need(0<=w<32 and w!=b and y==covered(board(a,PAIR))and len(y)==sum(a)==17,('table',b,w,a))
        yield b,w,a
def upper():
    Z=[prof(s)for s in Path(__file__).with_name('dyncap-soft.txt').read_text().splitlines()if s]
    need(len(set(Z))==len(Z)==32 and all(z[1]==4 for z in Z),'upper profiles')
    # Black 4 forces White 1. The latter automatically covers all four
    # lower starts of column 1. A score >=18 thus dominates a profile of
    # score exactly 18 and a[1]=4. Check coverage componentwise.
    need(goal(1,4) in G(0,SOFT),'forced opener')
    n=0
    for p in itertools.product(range(5),repeat=7):
        if sum(p)!=14:continue
        a=p[:1]+(4,)+p[1:]
        need(any(all(z[i]<=a[i] for i in range(8))for z in Z),('uncovered',a))
        n+=1
    need(n==8135,'profile count')
    print('PASS 32 rows, 32 upper profiles cover all',n,'threshold profiles',flush=True)
    return Z
def tagged(j,k,n=1):
    # j chooses which of the two first-column windows may fail.
    # k plays the same role in the fourth column. A failure in both
    # columns is forbidden by the union. A shared marker also protects
    # two boards against a failure on each. Equal markers inside a board.
    e,f=V7[j],V7[6+k]
    X=[e|f]
    for r in range(n):X.extend([e|(1<<(32+r)),f|(1<<(32+r))])
    return family(G(ALL^mask(str(j)+str(6+k)),PAIR)+tuple(X))
def joint(s,R):
    # The 17 designated windows and at most one failed internal seven can
    # be obtained together, with the very same first replies. It suffices
    # to forbid the union of each two still-uncovered internal windows.
    n=0
    for b,w,a in R[:16]:
        h=board(a,PAIR)
        L=tuple(v for v in V7 if not any(e&v==e for e in h))
        if len(L)<2:continue
        g=family(h+tuple(e|f for e,f in itertools.combinations(L,2)))
        s.check(cleared(g,[b],[w]),1,('simultaneous',b,w,a))
        n+=1
    need(n==6,'simultaneous cases')
    print('PASS 17 designated windows plus at most one internal failure in the SAME play',flush=True)
def events(s):
    # For ordinary openings protect all eight, even with both hard pairs.
    # This also supplies an answer to a marker played *before* any real cell:
    # use the answer to a fictitious 0 and protect all eight thereafter.
    for b,w in enumerate(GOOD):
        if b not in BAD:s.check(cleared(G(ALL,PAIR),[b],[w]),1,('ordinary',b))
    for j,k in itertools.product(range(2),repeat=2):
        h=tagged(j,k)
        need(permute(h)==family((e if e<(1<<32)else (e^(3<<32)))for e in tagged(1-j,1-k)),
             'marker label under reflection')
        for b,w in [(4,1),(8,13)]:
            s.check(cleared(h,[b],[w]),1,('union and marker',j,k,b))
    # The elementary alternative allowing either of the two first-column
    # windows to fail, but forbidding their union (the full vertical eight).
    h=family(G(ALL^3,PAIR)+(V7[0]|V7[1],))
    for b,w in [(4,1),(8,13)]:s.check(cleared(h,[b],[w]),1,('vertical 8',b))
    # With the full core and all eight demands, Black 4 forces White 1.
    s.check(cleared(G(3,SOFT),[4],[1]),0,'one failure can be forced')
    print('PASS one failure locally, one shared marker and all four choices of the two candidate windows',flush=True)
def run(name):
    R=list(rows());Z=upper()
    if name=='geometry':return
    with tempfile.TemporaryDirectory()as d:
        s=Replay(name,d)
        try:
            for z in Z:s.check(cleared(board(z,SOFT),[4],[1]),0,('cap',z))
            print('PASS 18 impossible after 4 -> 1, even with two soft contacts',flush=True)
            for b,w,a in R[:16]:
                s.check(cleared(board(a,PAIR),[b],[w]),1,('17',b,w,a))
            print('PASS 17 secured for every physical opening',flush=True)
            joint(s,R);events(s)
        finally:s.stop()
    print('PASS',name,dict(s.count),flush=True)
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'flex')
