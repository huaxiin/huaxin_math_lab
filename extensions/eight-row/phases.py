"""Finite obstruction to an arbitrary sequence of t/f choices with fixed
horizontal phases. All coordinates here are lifted to the integer strip.
"""
from itertools import product
from skeleton import Y, pieces

def catalogue():
    pool={}
    for i in range(6):
        for y in Y:
            opts={}
            for k,p,g,l in pieces(i,y):
                opts[(frozenset(p),frozenset(g),frozenset(l))]=k
            pool[i,y]=tuple(opts)
    return pool
def fits(sets,depth):
    # Choose switches for consecutive six-column blocks. Use disjointness
    # of their fixed cells and transverse lines only.
    constraints=[]
    for q,ops in product(range(depth),sets):
        t=6*q
        constraints.append([(frozenset((x+t,y)for x,y in p),frozenset((s,c+t)for s,c in g))for p,g,l in ops])
    def dfs(rest,p,g):
        if not rest:return True
        possible=[]
        for l in rest:
            pt=[(u,t)for u,t in l if p.isdisjoint(u) and g.isdisjoint(t)]
            if not pt:return False
            possible.append(pt)
        k=min(range(len(rest)),key=lambda i:len(possible[i]))
        head=possible.pop(k)
        return any(dfs(possible,p|u,g|t) for u,t in head)
    return dfs(constraints,set(),set())
def run(limit):
    pool=catalogue()
    viable=[]
    for tail in product(range(6),repeat=5):
        phase=(0,*tail)
        sets=[pool[i,y] for y,i in zip(Y,phase)]
        viable.append((phase,sets))
    counts=[len(viable)]
    print('Initial phase choices:',counts[-1],flush=True)
    for depth in range(1,limit+1):
        viable=[(p,z)for p,z in viable if fits(z,depth)]
        counts.append(len(viable))
        print('Blocks:',depth,'remaining:',len(viable),flush=True)
        if not viable:break
    return counts

if __name__=='__main__':
    if run(3)!=[7776,1892,33,0]:
        raise SystemExit("Unexpected phase counts")
    print("PASS: no packing of the 18 required skeletons")
