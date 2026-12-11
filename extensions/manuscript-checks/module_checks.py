"""Small independent checks for the interface example and a repeatable four-row tile."""
from functools import cache
from itertools import combinations, product
from seam_capacity import hitting_time
from seam_checks import bits


def black_wins(edges, size, black=0, white=0, black_turn=True):
    @cache
    def choose(b,w,attack):
        if any(not g&~b for g in edges):
            return True
        free=((1<<size)-1)&~(b|w)
        if not free or all(g&w for g in edges):
            return False
        if attack:
            return any(choose(b|m,w,False) for m in bits(free))
        return all(choose(b,w|m,True) for m in bits(free))
    return choose(black,white,black_turn)


def boundary_example():
    x,y,a,b,c=[1<<i for i in range(5)]
    first=[x|y]
    second=[x|y|a, x|y|b, x|a|c, y|b|c, a|b|c]
    for u,v in product(range(3),repeat=2):
        black=(x if u==1 else 0)|(y if v==1 else 0)
        white=(x if u==2 else 0)|(y if v==2 else 0)
        for turn in (True,False):
            assert black_wins(first,2,black,white,turn)==black_wins(second,5,black,white,turn)
    assert not black_wins(first,2) and black_wins(second+first,5)


def goals():
    local_positions=[
        [(0,0),(1,1),(2,2),(3,3)],[(1,0),(2,1),(3,2)],[(0,1),(1,2),(2,3)],
        [(0,2),(1,3)],[(0,3),(1,2),(2,1),(3,0)],[(1,3),(2,2),(3,1)]]
    local_positions+=[[(c,r) for c in range(4)] for r in range(4)]
    local_positions+=[[(c,r) for r in range(4)] for c in range(4)]
    masks=tuple(sum(1<<(4*r+c) for c,r in g) for g in local_positions)
    assert all((g&f).bit_count()<=1 for g,f in combinations(masks,2))
    return masks,local_positions


def four_row_checks():
    masks, positions=goals()
    # Enumerate every starting phase for each target family in the infinite tiling.
    local = [frozenset((c,r+s) for c,r in g) for g in positions for s in (-4,0,4,8)]
    for row in range(4):
        lines=[[(c,row) for c in range(4)],[(c,row+c) for c in range(4)]]
        lines += [[(c,row+j) for j in range(7)] for c in range(4)]
        if row<=1:
            lines.append([(c,row+3-c) for c in range(4)])
        assert all(any(group.issubset(line) for group in local) for line in lines)
    def paired(live):
        owner={}
        def augment(slot,seen):
            for m in bits(live[slot//2]):
                if m in seen:
                    continue
                seen.add(m)
                if m not in owner or augment(owner[m],seen):
                    owner[m]=slot
                    return True
            return False
        return all(augment(i,set()) for i in range(2*len(live)))
    @cache
    def within(b,w,limit):
        free=0xffff&~(b|w)
        live=[g&free for g in masks if not g&w]
        if any(g.bit_count()<2 for g in live):
            return False
        if 2*len(live)<=free.bit_count() and paired(live):
            return True
        if not limit:
            return False
        for move in bits(free):
            if not any(within(b|move,w|reply,limit-1) for reply in bits(free^move)):
                return False
        return True
    assert not within(0,0,5) and within(0,0,6)
    assert hitting_time(masks)==8


if __name__=='__main__':
    boundary_example()
    four_row_checks()
    print('Boundary profiles and separating context verified. Four-row module: d=6, q=8.')
