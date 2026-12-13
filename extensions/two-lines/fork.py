"""Short constraints versus genuine sevens. Recheck the critical 18-goal family."""
from itertools import combinations
from star import *

# Lower-left corners of the 2-by-2 cores, followed by the local black letters.
PLAY=[
    ((-1,-2),"bc"),((0,0),"ba"),((4,0),"bd"),((5,2),"bf"),
    ((6,4),"b"),((2,-4),"bd"),((-3,2),"bcf"),((-6,4),"ba")]
REPLY={"b":"g","a":"c","c":"a","d":"f","f":"d"}
SHORT={"b":"bg","a":"abc","c":"abc","d":"bdf","f":"bdf"}
def diag(x,y,t):
    return frozenset((x+i,y+t*i)for i in range(7))
UP=diag(0,-2,1)
DOWN=diag(-4,4,-1)

def pairing(goals):
    def visit(todo,used):
        if not todo:return ()
        g=min(todo,key=lambda e:len(e-used))
        for i,j in combinations(sorted(g-used),2):
            tail=visit(todo-{g},used|{i,j})
            if tail!=None:return ((i,j),)+tail
    ans=visit(set(goals),set())
    assert ans and len({i for p in ans for i in p})==2*len(ans)
    assert all(any(set(p)<=g for p in ans)for g in goals)
    return ans

def verify(rotate):
    def shift(z):
        x,y=z
        return (5-x,1-y) if rotate else z
    def transform(g):return frozenset(shift(i) for i in g)
    def guarded(goal):
        x,y=min(goal)
        # Test an actual placement, not just a list of residues.
        for p in BASE:
            i,j=x-p[0],y-p[1]
            if layer(i,j)!=(0,0):continue
            t=dict(zip(LETTERS,template(i,j,1)))
            return any(goal==frozenset(t[k]for k in r)for r in ["bg","abc","bdf","ceg","fgh"])
        return False
    packet=[]
    black=set();white=set()
    for (x,y),letters in PLAY:
        assert layer(x,y)==(0,0)
        t=dict(zip(LETTERS,template(x,y,1)))
        for z in letters:
            a,b=shift(t[z]),shift(t[REPLY[z]])
            g=transform(t[k]for k in SHORT[z])
            assert guarded(g)
            assert a!=b and not ({a,b}&(black|white))
            black.add(a)
            assert g-black=={b}
            white.add(b)
            packet.append(g)
    u,d=transform(UP),transform(DOWN)
    mark=shift((1,-1))
    assert u&d=={mark} and mark not in black|white
    assert not white&(u|d)
    black.add(mark)
    assert u-black=={shift((3,1))} and d-black=={shift((-1,1))}
    packet.extend([u,d])
    assert len(set(packet))==18
    assert all(len(g&h)<=1 for g,h in combinations(packet,2))
    assert len(set.union(set(),*packet))==35
    assert all(len(pairing(packet[:i]+packet[i+1:]))==17 for i in range(18))
    print("PASS critical family",rotate,"16 forced replies, 2 genuine sevens. All 18 deletions paired.")
    return [(2,*layer(*min(u))),(3,*layer(*min(d)))]

if __name__=='__main__':
    if not __debug__:raise RuntimeError("run without -O")
    a,b=verify(False),verify(True)
    assert a==[(2,1,0),(3,2,0)] and b==[(2,1,1),(3,2,1)]
    print("PASS disjoint forbidden pairs of classes",a,b)

