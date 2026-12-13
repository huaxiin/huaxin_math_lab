"""Direct coverage of actual sevens and online simulations for the paper."""
from random import Random
from collections import Counter
from online import Game,all_minimum,G,obstructions
from outer import alphabet,S
from direct import accepted as outer,cells
from inner import accepted as inner

def geometry():
    signatures=[]
    for d in (-1,0,1):
        for a in range(4):
            for b in range(4):
                pieces={}
                for t in range(7):
                    i,x=divmod(a+d*t,4)
                    j,y=divmod(b+t,4)
                    pieces.setdefault((i,j),set()).add(x+4*y)
                matches=[(t,e) for t,g in pieces.items() for e in G if g.issuperset(e)]
                assert matches
                signatures.append(matches)
    print('PASS 48 residue and direction classes of actual nonhorizontal sevens')

def simulate():
    rng=Random(81429)
    goals=alphabet(8,18)
    tests=0
    for n in range(4,11):
        for _ in range(400):
            items=[(rng.randrange(n-2),*rng.choice(goals)) for j in range(rng.randint(1,11))]
            physical=[cells(*r) for r in items]
            for offsets,predict in [(S,outer),((3,),inner)]:
                slots=[(i,tuple(4*i+x for x in offsets)) for i in range(-1,n+1)]
                v=obstructions(slots,physical)
                assert predict(items)==(v is None),(items,offsets,v)
                tests+=1
    print('PASS automata vs run criterion',tests,'cases',flush=True)
    stats=Counter()
    seq=[]
    for n in range(4,10):
        for trial in range(24):
            ts=all_minimum(n)
            if trial%3==2:
                ts=[]
                for y in range(4):
                    pred=inner if y in (1,2) else outer
                    items=[]
                    for j in range(4*n):
                        i=rng.randrange(1,n-3+1)
                        g=(i,*rng.choice(goals))
                        a,b=cells(*g)
                        if b<4*n and pred(items+[g]):items.append(g)
                    ts.extend((y,*cells(*t)) for t in items)
            board=Game(n,ts)
            while board.free:
                mode=trial%4
                if mode==0:x=rng.choice(sorted(board.free))
                elif mode==1:x=min(board.free,key=lambda p:(p[1],p[0]))
                elif mode==2:x=max(board.free,key=lambda p:(p[0]%4,p[1],p[0]))
                else:
                    vals=Counter()
                    for g in board.goals:
                        if board.white.isdisjoint(g):
                            for cell in g:
                                if cell in board.free:vals[cell]+=100//(len(g)-len(board.black.intersection(g)))
                    x=max(sorted(board.free),key=lambda p:vals[p])
                z=board.play(x)
                _,_,offer,wanted=board.history[-1]
                stats['rounds']+=1
                if offer is not None:stats['offer']+=1
                if wanted is not None and wanted[0]//4!=x[0]//4:stats['across']+=1
                if z!=wanted:stats['extra']+=1
            assert all(not board.white.isdisjoint(g) for g in board.goals)
            stats['games']+=1
    assert min(stats.values())>0 and stats['across']>0
    print('PASS online tests',dict(stats),flush=True)
    for y,k,gs in [(0,5,[(0,1,14),(0,5,18)]),(1,4,[(1,0,10),(1,4,14)])]:
        try:Game(k,gs)
        except ValueError as e:
            assert e.args[0][0]=='not defensible'
        else:raise AssertionError
    Game(3,[(1,0,7),(1,3,11)])
    try:Game(3,[(0,0,7),(0,3,11)])
    except ValueError:pass
    else:raise AssertionError
    print('PASS boundary examples for the two kinds of rows')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    geometry()
    simulate()

