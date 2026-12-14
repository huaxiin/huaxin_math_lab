"""A self-contained finite verification for two nested contact levels.
Only Python 3.10+ standard library. No imported game library or external file.
"""
from functools import cache
from itertools import product

NAMES="0 1 2 3 01 02 03 12 13 23 0012 0013 0023 0122 0123 0133 0233 1123 1233 00001123 00001233 00021133 00111233 00121333 00122233 00132233 01222333 0000112333333333 0002113333333333 0000000000132233 0000000001222333".split()
R=tuple(bytes(int(x)for x in v)for v in NAMES)

def check(b):
    if not b:raise AssertionError('failed verification')

@cache
def opts(g,c):
    n=len(g).bit_length()-1
    return tuple(bytes(x for k,x in enumerate(g)if ((k>>i)&1)==c)for i in range(n))

@cache
def cmp(a,b,black=True):
    """Can White enforce a <= b? Black moves up in a and down in b."""
    if len(a)+len(b)==2:return a[0]<=b[0]
    op=all if black else any
    return op([cmp(x,b,not black)for x in opts(a,int(black))]+
              [cmp(a,y,not black)for y in opts(b,int(not black))])

@cache
def join(a,b,black=True):
    """Can White keep a+b < 3? Black moves up in either."""
    if len(a)+len(b)==2:return a[0]+b[0]<3
    op=all if black else any
    return op([join(x,b,not black)for x in opts(a,int(black))]+
              [join(a,y,not black)for y in opts(b,int(black))])

def antichains(G,start=0):
    for i in range(start,len(G)):
        u=G[i]
        yield (u,)
        H=[v for v in G[i+1:]if not cmp(u,v)and not cmp(v,u)]
        for v in antichains(H):
            yield (u,)+v

def extremes(L,W):
    # Compare a hypothetical nonterminal game U with the known games and
    # their descendants. Only its child antichains L and W are needed.
    @cache
    def below(t,black):
        op=all if black else any
        return op([cmp(u,t,not black)for u in (L if black else W)]+
                  [below(v,not black)for v in opts(t,int(not black))])
    @cache
    def above(t,black):
        op=all if black else any
        return op([cmp(t,u,not black)for u in (W if black else L)]+
                  [above(v,not black)for v in opts(t,int(black))])
    admissible=all(below(u,True) for u in L)and all(above(u,True)for u in W)
    if admissible:
        admissible=all((not below(t,True) or below(t,False)) and (not above(t,True) or above(t,False))for t in R)
    eq=[t for t in R if below(t,True)and above(t,True)]if admissible else []
    below.cache_clear();above.cache_clear()
    return admissible,eq

def verify():
    check(len(R)==len(set(R))==31)
    for g in R:
        check(len(g)&(len(g)-1)==0 and all(0<=x<=3 for x in g))
        check(all(x<=y for i,x in enumerate(g)for j,y in enumerate(g)if (i&j)==i))
    check(all(cmp(g,h)and cmp(h,g)if g==h else not(cmp(g,h)and cmp(h,g))for g in R for h in R))
    A=list(antichains(R))
    accepted=0
    for L,W in product(A,repeat=2):
        if not all(cmp(w,l)for l in L for w in W):continue
        ok,eq=extremes(L,W)
        if ok:
            accepted+=1
            if len(eq)!=1:
                print('unresolved',L,W,eq)
                check(False)
    print('PASS',len(R),'representatives,',len(A),'nonempty antichains,',len(A)**2,'pairs,',accepted,'admissible')
    return True

def data():
    good=[g for g in R if join(g,R[0])]
    groups={}
    for g in good:
        x=tuple(join(g,h)for h in good)
        groups.setdefault(x,[]).append(g)
    X=sorted(groups.values(),key=lambda c:(-sum(join(c[0],g)for g in good),len(c[0]),c[0]))
    print('standalone safe',len(good),'interface classes',len(X))
    C=[z[0]for z in X]
    rows=[tuple(int(join(a,b))for b in C)for a in C]
    for i,z in enumerate(X):
        print(i,' '.join(NAMES[R.index(u)]for u in z),'|',''.join(map(str,rows[i])))
        check(all(join(u,v)==bool(rows[i][j])for u in z for j,y in enumerate(X)for v in y))
    @cache
    def height(a):
        k={j for j,v in enumerate(a)if v}
        return 1+max([height(b)for b in rows if {j for j,v in enumerate(b)if v}<k]+[0])
    print('longest chain',max(height(a)for a in rows))
    return C,rows

def sharp():
    """Tile (a,b,c); R+L>=3 on a cut gives just the three targets in the note."""
    L=[];R1=[]
    for t in range(8):
        a,b,c=((t>>i)&1 for i in range(3))
        L.append(2 if b and c else int(a and b))
        R1.append(2 if a and b else c)
    return bytes(L),bytes(R1),bytes(8)

def extend(g,tile):
    l,r,internal=tile
    return bytes(3 if u+l[k]>=3 or internal[k] else r[k]
                 for u in g for k in range(len(l)))

def transfer(C,rows,tile):
    # Compute exactly the effect of appending the tile.
    nex=[]
    for g in C:
        y=extend(g,tile)
        answers=tuple(int(join(y,h))for h in C)
        if any(answers):
            check(answers in rows)
            nex.append(rows.index(answers))
        else:
            nex.append(len(rows))
    return nex+[len(rows)]

def single_tests(C,rows,tile):
    harder=[{j for j,x in enumerate(row)if x}for row in rows]
    maxima=[]
    possible=[]
    for i,h in enumerate(harder):
        maximal=sorted(j for j in h if not any(harder[k]<harder[j]for k in h))
        maxima.append(maximal)
        y=extend(C[i],tile)
        if all(join(y,C[j])for j in maximal):
            possible.append(i)
    return maxima,possible

def example(C,rows):
    maxima,ok=single_tests(C,rows,sharp())
    check(maxima==[[10],[9],[8],[7],[5,6],[5],[6],[3],[2],[1],[0]])
    table=transfer(C,rows,sharp())
    seq=[0]
    while seq[-1]!=len(C)and len(seq)<13:seq.append(table[seq[-1]])
    print('Single-tile partner tests',maxima)
    print('Sharp example, transition',table)
    print('Starting at 0, first losing class 11',seq)
    check(seq==[0,1,2,3,4,5,7,8,9,10,11]and not ok)
    print('PASS ten-block bound is sharp')

if __name__=='__main__':
    verify()
    example(*data())
