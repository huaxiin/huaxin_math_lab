"""Balanced marker strips. Independent minimax on the disjoint residual
families. The white move need not be in the black component.
"""
from collections import Counter
from functools import cache
from itertools import permutations,product
from math import inf
from board import FIVE,SIX,EXTRA,lines,actual,paired,points

SEPARATOR=tuple('W'+''.join('W' if y<k else 'B' for k in (1,2,2,2))+'W' for y in range(7))
TILES={'A':FIVE,'B':SIX,'C':EXTRA}

def layout(word):
    assert word
    return [SEPARATOR[y].join(TILES[t][y] for t in word) for y in range(7)]

def clocks(word):
    a,b,c=(word.count(t) for t in 'ABC')
    q=2*a+3*b+c
    return 5*a+6*b+2*c,a+b,(q-1 if a else q-2 if b else 0),q

def join(es):
    x=0
    for g in es:x|=g
    return x

def decompose(es):
    work=list(es)
    while work:
        g=[work.pop()]
        mask=g[0]
        while True:
            j=next((i for i,e in enumerate(work) if e&mask),None)
            if j is None:break
            h=work.pop(j)
            mask|=h
            g.append(h)
        yield tuple(sorted(g))

@cache
def canon_connected(es):
    bits=list(points(join(es)))
    assert len(bits)<=6
    return min(tuple(sorted(sum(1<<j for j,u in enumerate(perm) if g&u) for g in es))
               for perm in permutations(bits))

@cache
def canon(es):
    parts=sorted(canon_connected(h) for h in decompose(es))
    pos=0
    out=[]
    for part in parts:
        out.extend(e<<pos for e in part)
        pos+=join(part).bit_length()
    return tuple(out)

def reduce(es):
    out=[]
    for g in sorted(set(es),key=lambda g:(g.bit_count(),g)):
        if not any(f&g==f for f in out):out.append(g)
    return canon(tuple(out))

@cache
def minimax(n,es):
    if not es:return 0,0
    if min(g.bit_count() for g in es)<2:return inf,inf
    done=paired(es)
    d=q=0
    for i in range(n):
        x=1<<i
        opt_d=opt_q=inf
        after=[e&~x for e in es]
        required={g for g in after if g.bit_count()==1}
        if len(required)>1:return inf,inf
        for j in range(n):
            y=1<<j
            if y==x or (required and y not in required):continue
            d2,q2=minimax(n-2,reduce([g for g in after if not g&y]))
            opt_d=min(opt_d,1+d2)
            opt_q=min(opt_q,1+q2)
        d=max(d,opt_d)
        q=max(q,opt_q)
    return (0 if done else d),q

def terms(limit):
    # Dictionary for (1-A-B-C)^{-1} and its two restrictions.
    from collections import defaultdict
    def multiply(allowed):
        rows=[Counter({(0,0,0,0):1})]
        for n in range(1,limit+1):
            row=Counter()
            for k,v in rows[-1].items():
                for sym in allowed:
                    f,e,d,q=clocks(sym)
                    row[k[0]+f,k[1]+e,k[2]+q,k[3]+q]+=v
            rows.append(row)
        return rows
    all3,bc,c=map(multiply,['ABC','BC','C'])
    for j in range(limit+1):
        res=Counter()
        for (f,e,d,q),v in c[j].items():res[f,e,0,q]+=v
        for (f,e,d,q),v in (bc[j]-c[j]).items():res[f,e,d-2,q]+=v
        for (f,e,d,q),v in (all3[j]-bc[j]).items():res[f,e,d-1,q]+=v
        assert res==Counter(clocks(''.join(seq)) for seq in product('ABC',repeat=j))
        assert sum(res.values())==3**j
    print('PASS word series through length',limit)

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    terms(9)
    assert Counter(''.join(SEPARATOR))=={'B':21,'W':21}
    for t in range(1,4):
        for u in product('ABC',repeat=t):
            word=''.join(u)
            rows=layout(word)
            colors,z,es=actual(rows)
            f,e,d,q=clocks(word)
            assert f==len(z)
            combined=canon(tuple(sorted(es)))
            result=minimax(f,combined)
            assert (d,q)==result,(word,result,d,q)
        print('PASS all',3**t,'words of length',t,minimax.cache_info(),flush=True)
if __name__=='__main__':main()

