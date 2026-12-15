"""Trade-off for any positive number of copies. Run with flex or prove.
The upper test omits even the pairwise unions, so it does not assume a
local cap on the number of failed internal sevens. The product lemma gives
the n-board conclusion. No preexisting solver binary or network is needed.
"""
import sys,itertools,tempfile
from pathlib import Path
from adaptive import (prof,PAIR,board,V7,TABLE,permute,Replay,family,cleared,need,covered)
# Per opening it suffices to keep at least 16 slots. Some rows can keep 17.
MENU=[
(8,'41042114'),(4,'41141114'),(8,'41042114'),(13,'14030314'),
(1,'04033420'),(8,'41042114'),(4,'41041124'),(13,'04133410'),
(13,'14300323'),(4,'41141114'),(8,'41042104'),(1,'14230114'),
(8,'41042114'),(8,'41042114'),(4,'42041114'),(13,'34100314')]
def tagged(a,r=32,one=True):
    h=board(a,PAIR)
    # Already forbidden sevens induce only redundant supersets.
    L=[v for v in V7 if not any(v&e==e for e in h)]
    g=family(h+(tuple(e|f for e,f in itertools.combinations(L,2)) if one else ())+
                    tuple(e|(1<<r) for e in L))
    need(len(g)<=64 and all(e<1<<34 for e in g),'engine range')
    return g
def upper():
    Z=[prof(s)for s in Path(__file__).with_name('pairblind.txt').read_text().splitlines()if s]
    need(len(Z)==len(set(Z))==52 and all(z[1]==4 for z in Z),'cap list')
    n=0
    for p in itertools.product(range(5),repeat=7):
        if sum(p)!=13:continue
        a=p[:1]+(4,)+p[1:]
        need(any(all(x<=y for x,y in zip(z,a))for z in Z),('uncovered',a))
        n+=1
    need(n==7875,'threshold count')
    print('PASS 52 upper profiles cover',n,'threshold profiles after 4 -> 1',flush=True)
    return Z
def lower():
    for b,(w,a)in enumerate(MENU):
        v=prof(a);g=board(v,PAIR);r=v[4:]+v[:4]
        need(0<=w<32 and w!=b and len(covered(g))==sum(v)>=16,('score',b))
        need(permute(tagged(v))==tagged(r,33),('vertical reflection',b))
    # If the very first play in the local copy is a Black marker,
    # White plays 4 on the real board. Use the strategy proven even
    # with the extra Black stone at 1. Its profile guards all eight.
    need(all(prof(MENU[1][1]))and MENU[1][0]==4,'marker first')
    print('PASS 32 real openings by reflection and one virtual opening',flush=True)
def run(kind):
    Z=upper();lower()
    if kind=='geometry':return
    with tempfile.TemporaryDirectory()as d:
        s=Replay(kind,d)
        try:
            for z in Z:s.check(cleared(tagged(z,one=False),[4],[1]),0,('joint upper',z))
            print('PASS score 17 precludes a common marker even without a cap on local failures',flush=True)
            for b,(w,t)in enumerate(MENU):
                a=prof(t)
                s.check(cleared(tagged(a),[b],[w]),1,('coupled',b,w,t))
                print('PASS opening',b,w,t,flush=True)
        finally:s.stop()
    print('PASS',kind,dict(s.count),flush=True)
if __name__=='__main__':run(sys.argv[1]if len(sys.argv)>1 else 'flex')
