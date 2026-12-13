"""Create the two small advisory files for the Lean proofs.
The Lean programs recompute all legal moves and winning/pairing tests.
"""
from functools import cache
from pathlib import Path
from middle import base,simplify,win,bits
H=base+tuple((13<<(4*i))|(1<<(16+i)) for i in range(4))

def encode(n,size):
    out=''
    for j in range(size):
        out+=chr(33+n%90)
        n//=90
    assert n==0
    return out


def pairs(es,free):
    if not es:return True
    if 2*len(es)>free.bit_count():return False
    e=min(es,key=lambda a:(a&free).bit_count())
    for i in bits(e&free):
        for j in bits((e&free)&~(2*i-1)):
            if pairs(tuple(v for v in es if v!=e),free^(i|j)):return True
    return False


fail={}
@cache
def solve(gs,free,k,upper):
    if pairs(gs,free):return True
    if not k:return False
    singleton=next((g for g in gs if g.bit_count()==1),None)
    if singleton is not None:
        fail[gs,free,k]=singleton
        return False
    if upper and not win(simplify(gs)):return False
    def rank(x):
        return sum(60//(g.bit_count()-1) for g in gs if g&x)
    order=sorted(bits(free),key=rank,reverse=True)
    for x in order:
        for y in order:
            if x!=y and solve(tuple(g&~x for g in gs if not g&y),free^x^y,k-1,upper):
                break
        else:
            fail[gs,free,k]=x
            return False
    return True

adversary=[]
@cache
def refute(gs,free,k):
    assert not solve(gs,free,k,False)
    if not k:return 0
    x=fail[gs,free,k]
    row=[x.bit_length()-1]+[0]*20
    adversary.append(row)
    node=len(adversary)
    if x not in gs:
        for y in bits(free^x):
            row[y.bit_length()]=refute(tuple(g&~x for g in gs if not g&y),free^x^y,k-1)
    return node

white=[]
@cache
def defend(b,w):
    free=((1<<20)-1)^b^w
    gs=tuple(e&~b for e in H if not e&w)
    assert win(simplify(gs))
    if pairs(gs,free):return 0
    assert w.bit_count()<8
    p=len(white)+1
    row=[0]*20
    white.append(row)
    for i in bits(free):
        score=lambda j:sum(60//((e&~i).bit_count()) for e in gs if e&j)
        opts=sorted(bits(free^i),key=score,reverse=True)
        for j in opts:
            if solve(tuple(g&~i for g in gs if not g&j),free^i^j,7-w.bit_count(),True):break
        else:raise AssertionError
        row[i.bit_length()-1]=j.bit_length()-1+20*defend(b|i,w|j)
    return p


black=[]
def rem(b,w):
    return simplify(g&~b for g in base if not g&w)

@cache
def attack(b,w):
    """Ordinary forced win in the 16-cell game, next Black."""
    gs=rem(b,w)
    assert not win(gs)
    if not gs[0]:return 0
    free=65535^(b|w)
    opts=sorted(bits(free),key=lambda i:-sum(60//e.bit_count() for e in gs if e&i))
    for x in opts:
        nb=b|x
        if not rem(nb,w)[0] or all(not win(rem(nb,w|y)) for y in bits(free^x)):
            break
    else:raise AssertionError
    p=len(black)+1
    row=[x.bit_length()-1]+[0]*17
    black.append(row)
    if rem(nb,w)[0]:
        for y in bits(free^x):
            row[1+y.bit_length()-1]=attack(nb,w|y)
    return p


scripts=[(1,0,2),(1,6,13,2,3),(1,13,3,0),(4,8,5,6),(1,6,13,5,7)]

@cache
def prepare(b,w,seq):
    if not win(rem(b,w)):
        return -attack(b,w)
    if not seq:return 0
    i,*rest=seq
    assert not (b|w)&(1<<i)
    nb=b|1<<i
    p=len(black)+1
    row=[i]+[0]*17
    black.append(row)
    row[-1]=attack(nb,w)
    for y in bits(65535^(nb|w)):
        z=prepare(nb,w|y,tuple(rest))
        row[y.bit_length()]=2*abs(z)+(z<0)
    return p


def write(name,data,check):
    dst=Path(__file__).resolve().with_name(name)
    if check:assert dst.read_bytes()==data.encode('ascii')
    else:dst.write_bytes(data.encode('ascii'))
    print(name,len(data),'bytes',flush=True)


def main(check=False):
    if not __debug__:raise RuntimeError('Enable assertions')
    assert refute(H,(1<<20)-1,7)==1
    print(len(adversary),'distinct lower decision nodes',flush=True)
    write('port-lower.dat',''.join(encode(x,3) for g in adversary for x in g),check)
    assert defend(0,0)==1
    print(len(white),'distinct white decision nodes',flush=True)
    write('port-white.dat',''.join(encode(x,3) for g in white for x in g),check)
    roots=[prepare(0,0,seq) for seq in scripts]
    print(roots,len(black),'distinct black decision nodes',flush=True)
    write('port-black.dat',''.join(encode(x,3) for x in roots)+
          ''.join(encode(x,3) for g in black for x in g),check)


if __name__=='__main__':
    import sys
    main('--check' in sys.argv)


