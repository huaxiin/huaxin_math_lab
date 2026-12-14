"""Independent outcome check of the 9-block / 10-block example.
This does not use the order of games, the search program, or the
reduction of a long chain to representatives.
"""
from functools import lru_cache
def cells(x):
    while x:
        yield x&-x
        x&=x-1

def game(n):
    g=[]
    for j in range(n-1):
        a,b,c,d,e,f=(1<<(3*j+i)for i in range(6))
        g.extend((c|e|f,a|b|d|e,a|b|e|f))
    return tuple(sorted(g))

def simplify(g):
    """Remove redundant supersets and any edge with two private cells."""
    m=[]
    for e in sorted(set(g)):
        if not any(e&t==t for t in m):m.append(e)
    while True:
        allcells=many=pairs=0
        for e in m:
            if e.bit_count()<2:return (0,)
            if e.bit_count()==2:
                if pairs&e:return (0,)
                pairs|=e
            many|=allcells&e
            allcells|=e
        q=[e for e in m if (e&~many).bit_count()<2]
        if len(q)==len(m):break
        m=q
    return tuple(m)

@lru_cache(maxsize=160000)
def white(g):
    if not g:return True
    if not g[0]:return False
    score={}
    for e in g:
        for b in cells(e):score[b]=score.get(b,0)+(16>>e.bit_count())
    moves=sorted(score,key=score.get,reverse=True)
    for b in moves:
        must=next((e^b for e in g if e&b and e.bit_count()==2),None)
        if not any(white(simplify(e&~b for e in g if not e&w))for w in ([must]if must else moves)if w!=b):return False
    return True

if __name__=='__main__':
    for n in (9,10):
        a=white(simplify(game(n)))
        print(n,'blocks,',len(game(n)),'targets. White wins?',a,white.cache_info(),flush=True)
        if a!=(n==9):raise ValueError('incorrect result')
