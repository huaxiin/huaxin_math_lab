"""Finite strategy for the four-row interface.
Use board = Game(number_of_tiles, [(row,left,right), ...]).
Coordinates are zero-based. Each end of an interval is included.
board.play((x,y)) registers a black move and returns the legal white move.
"""
from review import G,signals,rows,root,read,board as tilecells
from itertools import product
from functools import cache

def obstructions(slots,goals):
    """A certificate of failure of universal matching, or None.
    slots = [(i,X)] in increasing i, nonempty X a subset of physical
    columns 4*i,...,4*i+3, expressed in full coordinates.
    For every contiguous run, test the goals with full slots in that run.
    """
    if not goals:return None
    n=len(slots)
    table=[]
    for a,b in goals:
        full=[t for t,(i,X) in enumerate(slots) if a<=4*i and 4*i+3<=b]
        if len(full)<2:
            return ('short',(a,b),tuple(full))
        core=[t for t,(i,X) in enumerate(slots) if a<=X[0] and X[-1]<=b]
        assert min(core)<=min(full)<=max(full)<=max(core)
        table.append((a,b,full[0],full[-1],core[0],core[-1]))
    for l in range(n):
        for r in range(l+1,n):
            groups={}
            for a,b,c,d,u,v in table:
                if not l<=c<=d<=r:continue
                i,j=max(u,l),min(v,r)
                size=j-i+1
                assert size>=2
                if size<=3:
                    groups.setdefault((i,size),[]).append((a,b))
            # A chain ending at its jth goal keeps just the last two
            # right endpoints.  An extra sentinel stands for no bound.
            chains={}
            for i in range(l,r+1):
                active=chains.get(i,{})
                for m in (2,3):
                    for a,b in groups.get((i,m),()):
                        for (s,t),chain in active.items():
                            if s is not None and not any(s<x<a for x in slots[i-1][1]):
                                continue
                            new=chain+((a,b),)
                            if m==2:return ('chain',l,r,new)
                            chains.setdefault(i+2,{})[t,b]=new
                        if m==2:
                            chains.setdefault(i+1,{})[None,b]=((a,b),)
    return None

def guard_pairs(gs,free):
    # A small augmenting path calculation with two demands per edge.
    demand=[tuple(x for x in g if x in free) for g in gs for _ in (0,1)]
    mate={}
    def push(v,tried):
        for x in demand[v]:
            if x in tried:continue
            tried.add(x)
            if x not in mate or push(mate[x],tried):
                mate[x]=v
                return True
        return False
    if not all(push(v,set()) for v in range(len(demand))):
        raise ValueError('invalid guard leaf')
    assigned={v:x for x,v in mate.items()}
    return {x:assigned[v^1] for x,v in mate.items()}

class Tile:
    def __init__(self):
        self.b=set()
        self.w=set()
        self.released=set()
        self.node=root
        self.pairs={}

    def active(self,y):
        return bool(self.node) and y not in self.released and self.w.isdisjoint(rows[y]) and not self.b.issuperset(signals[y])

    def local(self,x):
        assert x not in self.b|self.w
        ready=[self.active(y) for y in range(4)]
        self.b.add(x)
        assert all(not self.b.issuperset(g) for g in G)
        if not self.node:
            if x not in self.pairs:return None,None
            w=self.pairs.pop(x)
            assert self.pairs.pop(w)==x and w not in self.b|self.w
            self.w.add(w)
            return w,None
        self.node,action=divmod(read(1+(self.node-1)*16+x),20)
        if action<16:
            assert action not in self.b|self.w
            self.w.add(action)
            w,offer=action,None
        else:
            offer=action-16
            assert ready[offer]
            self.released.add(offer)
            w=None
        if not self.node:
            goals=G+tuple(row for y,row in enumerate(rows) if y not in self.released)
            self.pairs=guard_pairs([g for g in goals if self.w.isdisjoint(g)],tilecells-self.b-self.w)
        return w,offer

class Game:
    def __init__(self,n,targets,verify=True):
        if n<1:raise ValueError('need at least one tile')
        self.a=[Tile() for _ in range(n)]
        self.free={(x,y) for y in range(4) for x in range(4*n)}
        self.black=set()
        self.white=set()
        self.open=[list(range(n)) for _ in range(4)]
        self.todo=[[] for _ in range(4)]
        self.log=[]
        self.history=[]
        self.verify=verify
        self.goals=[[(4*i+x%4,x//4) for x in e] for e in G for i in range(n)]
        for y,l,r in targets:
            if not 0<=l<=r<4*n or not 0<=y<4:raise ValueError('invalid coordinates')
            self.todo[y].append((l,r))
            self.goals.append([(x,y) for x in range(l,r+1)])
        for y in range(4):
            fail=obstructions(self.slots(y),self.todo[y])
            if fail:raise ValueError(('not defensible',y,fail))

    def slots(self,y,skip=()):
        return [(i,tuple(4*i+j%4 for j in signals[y] if (4*i+j%4,y) not in self.black))
                for i in self.open[y] if i not in skip]

    def drop(self,i,y):
        # White in a whole row, or a permanent local promise to guard it.
        if i in self.open[y]:
            self.open[y].remove(i)
            self.todo[y]=[(a,b) for a,b in self.todo[y] if not (a<=4*i and 4*i+3<=b)]

    def exchange(self,i,y):
        if i not in self.open[y]:return None
        if not self.todo[y]:
            self.open[y].remove(i)
            return None
        k=self.open[y].index(i)
        for nbr in (k-1,k+1):
            if not 0<=nbr<len(self.open[y]):continue
            v=self.open[y][nbr]
            X=dict(self.slots(y,(i,)))[v]
            p=X[-1] if nbr<k else X[0]
            rem=[(a,b) for a,b in self.todo[y] if not a<=p<=b]
            if obstructions(self.slots(y,(i,v)),rem) is not None:continue
            self.todo[y]=rem
            self.open[y].remove(i)
            self.open[y].remove(v)
            return p,y
        raise AssertionError('no legal exchange')

    def play(self,black):
        if black not in self.free:raise ValueError('not a free cell')
        x,y=black
        i,u=divmod(x,4)
        self.black.add(black)
        self.free.remove(black)
        if self.verify:assert all(not self.black.issuperset(g) for g in self.goals)
        w,offer=self.a[i].local(u+4*y)
        wanted=(4*i+w%4,w//4) if w is not None else None
        if offer is not None:wanted=self.exchange(i,offer)
        for r in range(4):
            if not self.a[i].active(r):self.drop(i,r)
        if wanted is not None:assert wanted not in self.black
        white=wanted if wanted in self.free else min(self.free)
        self.free.remove(white)
        self.white.add(white)
        r=white[1]
        self.todo[r]=[(a,b) for a,b in self.todo[r] if not a<=white[0]<=b]
        if self.verify:
            for r in range(4):
                assert obstructions(self.slots(r),self.todo[r]) is None
        self.history.append((black,white,offer,wanted))
        return white

def all_minimum(n):
    return [(y,a,a+k-1) for y,k in enumerate((15,12,12,15)) for a in range(4*n-k+1)]

