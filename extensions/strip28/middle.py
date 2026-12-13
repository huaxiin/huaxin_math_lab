"""Generate the finite interfaces and verify attack trees on short blocks."""
from pathlib import Path
from itertools import product
from collections import Counter
from functools import cache
from four import need,opposite,flip,active,weaker

root=Path(__file__).resolve().parent
def parse(row):
    a,b,c,d,t=map(int,row.split())
    return (a,b,c,d),t
S=list(map(parse,(root/'states.dat').read_text('ascii').splitlines()))
def edge(*ids):
    return frozenset(ids)
def goals(h,p,low):
    values,d=p
    def coord(i):return i if low else 4*(h-1-i//4)+i%4
    for x,r in enumerate(values):
        yield edge(*(coord(x+4*t)for t in range(r)))
    for k,g in [(1,(1,4)),(2,(2,7)),(0,(2,5,8)),(0,(1,6,11))]:
        if k==0 or k&d:yield edge(*map(coord,g))

@cache
def base(h):
    f={edge(*(x+4*y for x in range(4)))for y in range(h)}
    for y in range(h-3):
        f.add(edge(*(x+4*(y+x) for x in range(4))))
        f.add(edge(*(x+4*(y+3-x) for x in range(4))))
    for x in range(4):
        for y in range(h-6):
            f.add(edge(*(x+4*t for t in range(y,y+7))))
    return frozenset(f)
def bound(u): return S.index(u)
reflect=[bound(flip(u))for u in S]
dual=[bound(opposite(u))for u in S]
def rep(i,j):
    return min((i,j),(reflect[i],reflect[j]),(dual[j],dual[i]),(reflect[dual[j]],reflect[dual[i]]))
def reps():
    return sorted({rep(i,j)for i,j in product(range(len(S)),repeat=2)})
@cache
def endpoints():
    return [i for i,u in enumerate(S) if not any(weaker(v,u) and v!=u for v in S)]

def critical():
    W=endpoints()
    need(len(W)==9 and all(reflect[i]in W for i in W),'nine weakest boundaries')
    # The top of a block with output label j has obligations opposite(j).
    need(all(any(weaker(S[j],u)for j in W)for u in S),'profile dominance')
    return {rep(i,dual[j]) for i in W for j in W}

def check_symmetries(h):
    # The two generators act on targets as coordinate bijections.
    def turn(g,fn):return frozenset(frozenset(fn(i)for i in e) for e in g)
    lr=lambda i:i^3
    tb=lambda i:4*(h-1-i//4)+i%4
    need(turn(base(h),lr)==base(h)==turn(base(h),tb))
    for i,u in enumerate(S):
        for low in (True,False):
            f=frozenset(goals(h,u,low))
            need(turn(f,lr)==frozenset(goals(h,flip(u),low)),'left-right symmetry')
            need(turn(f,tb)==frozenset(goals(h,u,not low)),'top-bottom symmetry')
            for v in (S[j]for j in endpoints()if weaker(S[j],u)):
                need(all(any(k<=g for k in f)for g in goals(h,v,low)),'invalid weakening')

HEIGHTS=(6,7,8,9,10)
def target_list(h,i,j):
    lines=[edge(*(x+4*y for x in range(4)))for y in range(h)]
    for step in (1,-1):
        for y in range(h-3):
            lo=y if step==1 else y+3
            lines.append(edge(*(x+4*(lo+x*step)for x in range(4))))
    for x in range(4):
        for y in range(h-6):lines.append(edge(*(x+4*t for t in range(y,y+7))))
    need(frozenset(lines)==base(h))
    return lines+list(goals(h,S[i],True))+list(goals(h,S[j],False))

def check_tree(lines,word,h,counts):
    src=iter(word)
    def subtree(black,depth=0):
        v=next(src,-1)
        need(v>=0 and depth<40,'truncated or too deep')
        k,b=divmod(v,128)
        counts['nodes']+=1
        counts['depth']=max(counts['depth'],depth)
        if not k:
            need(v<len(lines),'goal index')
            free=lines[v]-black
            need(len(free)<=1,'premature win')
            return free
        need(b<4*h and b not in black and k<=64,'invalid attack')
        counts['moves']+=1
        children=[subtree(black|{b},depth+1)for _ in range(k)]
        need(not children[0].intersection(*children),'white reply meets all continuations')
        return frozenset([b]).union(*children)
    subtree(frozenset())
    need(next(src,None)is None,'unused tokens')

def controls():
    ok=[edge(0,1),edge(0,2)]
    # Black plays 0. The two child threats require different replies.
    check_tree(ok,[256,0,1],1,Counter())
    for word in ([256,0,0],[256,0],[256,0,1,2],[0],[260,0,1],[256,256,0,1,1]):
        try:check_tree(ok,word,1,Counter())
        except ValueError:pass
        else:raise ValueError('accepted invalid tree')
    print('PASS support checker rejected six invalid trees')

def main():
    need(len(S)==len(set(S))==66 and len(reps())==1126)
    req=critical()
    need(len(req)==25,'critical classes')
    for h in HEIGHTS:check_symmetries(h)
    counted={h:Counter()for h in HEIGHTS}
    proved=set()
    for row in (root/'support.dat').read_text('ascii').splitlines():
        h,i,j,*word=map(int,row.split())
        need(h in counted and 0<=i<66 and 0<=j<66,'invalid label')
        k=(h,i,dual[j])
        need(k not in proved and k[1:] in req,'unexpected class')
        check_tree(target_list(h,i,j),word,h,counted[h])
        proved.add(k)
    need(proved=={(h,*r)for h in HEIGHTS for r in req},'missing critical case')
    print('PASS',len(proved),'support trees, all pairs of surviving profiles at heights',HEIGHTS,flush=True)
    for h,c in counted.items():print('H',h,dict(c))
    controls()
if __name__=='__main__':
    need(active()[1]==S,'states')
    main()

