"""Generate a winning table for the four simultaneous row interfaces."""
from functools import cache
from pathlib import Path
from make_port import encode,write,pairs
from middle import base,simplify,win,bits
F=[15<<(4*i) for i in range(4)]
S=[13,128,2048,13<<12]
FULL=(1<<16)-1
nodes=[]

def live(b,w,j):
    return not F[j]&w and b&S[j]!=S[j]

def game(b,w,r):
    return tuple(e&~b for e in base+tuple(F[j] for j in range(4) if not r>>j&1) if not w&e)

@cache
def strategy(b,w,r):
    f=FULL^b^w
    es=game(b,w,r)
    if any(not g for g in es):return -1
    if pairs(es,f):return 0
    active=[i for i in range(4) if not r>>i&1 and live(b,w,i)]
    prelim=base+tuple(F[i]|(1<<(16+i) if i in active else 0)
                      for i in range(4) if not r>>i&1)
    if not win(simplify(e&~b for e in prelim if not w&e)):return -1
    row=[0]*16
    def rank(x):
        return -sum(60//g.bit_count() for g in es if g&x)
    order=sorted(bits(f),key=rank)
    for x in order:
        nb=b|x
        if any(not g&~nb and not g&w for g in base):return -1
        def variants():
            for i in sorted(active,key=lambda i:not S[i]&x):
                yield (16+i,w,r|1<<i)
            for y in order:
                if x!=y:yield (y.bit_length()-1,w|y,r)
        for a,w1,r1 in variants():
            child=strategy(nb,w1,r1)
            if child>=0:break
        else:return -1
        row[x.bit_length()-1]=a+20*child
    nodes.append(row)
    return len(nodes)

def main(check=False):
    if not __debug__:raise RuntimeError('Enable assertions')
    p=strategy(0,0,0)
    print('switching root',p,'visited',strategy.cache_info(),flush=True)
    assert p>0 and p==len(nodes)
    write('switch.dat',encode(p,3)+''.join(encode(u,3) for row in nodes for u in row),check)

if __name__=='__main__':
    import sys
    main('--check' in sys.argv)

