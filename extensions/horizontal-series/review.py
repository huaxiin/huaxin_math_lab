"""Independent replay of the physical switching policy.
No use of the search code. Python 3.10+, standard library."""
from functools import cache
from pathlib import Path
def cells(y):return tuple(range(4*y,4*y+4))
rows=tuple(cells(y) for y in range(4))
signals=((0,2,3),(7,),(11,),(12,14,15))
G=tuple(tuple(x+4*y for y in range(4)) for x in range(4))+(
    (0,5,10,15),(3,6,9,12),(1,4),(2,5,8),(1,6,11),
    (13,8),(14,9,4),(13,10,7))
board=frozenset(range(16))
data=Path(__file__).with_name('switch.dat').read_bytes()
assert all(33<=v<=122 for v in data)
def read(i):
    return sum((data[3*i+k]-33)*90**k for k in range(3))
root=read(0)
assert len(data)==3+48*root

def guard(active,remaining):
    # Two copies of each demanded edge on the left and cells on the
    # right. Augment until each left copy has a distinct cell.
    copies=[tuple(i for i in e if i in remaining) for e in active for _ in range(2)]
    match={}
    def augment(j,seen):
        for x in copies[j]:
            if x in seen:continue
            seen.add(x)
            if x not in match or augment(match[x],seen):
                match[x]=j
                return True
        return False
    return all(augment(j,set()) for j in range(len(copies)))

seen=set()
events=[0]*5
calls=0
@cache
def check(b,w,fired,node):
    global calls
    calls+=1
    assert b.isdisjoint(w) and (b|w)<=board
    goals=G+tuple(row for y,row in enumerate(rows) if y not in fired)
    assert all(not b.issuperset(e) for e in goals)
    free=board-b-w
    if node==0:
        assert guard([e for e in goals if w.isdisjoint(e)],free)
        return 1,0
    assert 1<=node<=root and free
    seen.add(node)
    leaves=depth=0
    for x in free:
        child,act=divmod(read(1+(node-1)*16+x),20)
        assert child<node
        b1=b|{x}
        assert all(not b1.issuperset(e) for e in G)
        if act<16:
            assert act in free and act!=x
            sub,d=check(b1,w|{act},fired,child)
            events[-1]+=1
        else:
            y=act-16
            assert 0<=y<4 and y not in fired
            assert w.isdisjoint(rows[y]) and not b.issuperset(signals[y])
            sub,d=check(b1,w,fired|{y},child)
            events[y]+=1
        depth=max(depth,d+1)
        leaves+=sub
    return leaves,depth

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    z=frozenset()
    leaves,depth=check(z,z,z,root)
    print('PASS switching policy. Stored',root,'reachable decisions',len(seen),
          'positions',calls,'visits to leaves',leaves,'max depth',depth)
    print('Offers by row and single-cell replies',events,'branches',sum(events))

if __name__=='__main__':main()
