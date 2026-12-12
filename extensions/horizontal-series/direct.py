"""Checks using actual intervals, representatives and matchings, with no recurrence."""
from functools import cache
from itertools import product,combinations
from random import Random
from outer import S,alphabet,build,lump,terms,letter,start,step
from middle import win,simplify,base,prepare

def cells(i,m,l,c):
    return 4*i-l,4*(i+m)+c-1

def accepted(items):
    if not items:return True
    groups=[[] for _ in range(max(a[0] for a in items)+1)]
    for i,m,l,c in items:
        groups[i].append((m,l,c))
    q=start
    for group in groups:
        q=step(q,letter(group))
        if q is None:return False
    return True

@cache
def all_pairs(n):
    # For each subset of n slots return a bitset of all adjacent
    # matching configurations which put a whole pair inside.
    options=[j for j in range(1<<(n-1)) if not j&(j<<1)]
    hit=[sum(1<<t for t,j in enumerate(options) if j&r&(r>>1)) for r in range(1<<n)]
    return hit

def direct(gs,slots):
    if not gs:return True
    if len(slots)<2:return False
    # Merge choices having exactly the same incidences.
    options=[]
    for tab in slots:
        unique={}
        for x in tab:
            unique[tuple(a<=x<=b for a,b in gs)]=x
        options.append(tuple(unique.values()))
    hit=all_pairs(len(slots))
    for points in product(*options):
        left=-1
        for a,b in gs:
            left&=hit[sum(1<<i for i,t in enumerate(points) if a<=t<=b)]
            if not left:return False
    return True

def online(gs,slots):
    for b in range(len(slots)):
        for v in (b-1,b+1):
            if not 0<=v<len(slots):continue
            p=slots[v][-1] if v<b else slots[v][0]
            rest=tuple(t for j,t in enumerate(slots) if j not in (b,v))
            pending=tuple((a,c) for a,c in gs if not a<=p<=c)
            if direct(pending,rest):break
        else:
            if gs:return False
    return True

def check(items,reply=False):
    gs=tuple(cells(*g) for g in items)
    n=max(i+m for i,m,l,c in items)+2
    slots=tuple(tuple(4*j+r for r in S) for j in range(-1,n-1))
    value=direct(gs,slots)
    assert accepted(items)==value,(gs,value)
    if value and reply:assert online(gs,slots)
    return value

def geometry():
    for y in [0,3]:
        for seq,r in [((1,0,2),7),((1,6,13,2,3),14),((1,13,3,0),11)]:
            prepare(tuple(t^12 if y else t for t in seq),r,y)
    assert win(simplify(base+tuple((13<<(4*y))|(1<<(16+y)) for y in range(4))))
    for y in [1,2]:
        assert win(simplify(base+((15<<(4*y))|(1<<16),)))
        assert win(simplify(base+((15<<(4*y))|(1<<16),(8<<(4*y))|(1<<16)|(1<<17))))
    assert not check([(0,2,0,0),(1,2,1,0)])
    print('PASS local games and example',flush=True)

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    geometry()
    records=alphabet(8,18)
    pairs=[(j,g,h) for j in (1,2,3) for g,h in product(records,repeat=2)]
    got=sum(check([(0,*g),(j,*h)]) for j,g,h in pairs)
    print('Direct two-target tests',len(pairs),got,'accepted',flush=True)
    A=[r for r in records if r[0]==2]
    B=[r for r in records if r[0]==3]
    cnt=sum(check([(0,*g),(1,*h),(3,*t)],True) for g,h,t in product(A,B,A))
    print('Direct three-target chain tests',len(A)**2*len(B),cnt,'accepted',flush=True)
    r=Random(3497)
    cases=good=0
    for n in range(2,8):
        for _ in range(600):
            items=[(r.randrange(n),*r.choice(records)) for j in range(r.randint(1,9))]
            good+=check(items,True)
            cases+=1
    print('Direct mixed tests',cases,good,'accepted',flush=True)
    for n in range(2,9):
        for _ in range(200):
            slots=[tuple(sorted(r.sample(range(4*i,4*i+4),r.randint(1,4)))) for i in range(n)]
            gs=[tuple(sorted(r.sample(range(4*n),2))) for _ in range(r.randint(1,5))]
            if direct(gs,slots):assert online(gs,slots)
    print('PASS 1400 samples with nonuniform supports',flush=True)
    # Lengths 8..15, left-aligned special case. Compare with
    # the closed recurrence from the earlier three-state construction.
    v=list(terms(lump(build(alphabet(8,15,True))[1]),100))
    assert v[:3]==[1,256,7936]
    assert all(v[i+3]==16*v[i+2]+4080*v[i+1]-61440*v[i] for i in range(97))
    print('PASS aligned specialization',v[:5],flush=True)

if __name__=='__main__':main()

