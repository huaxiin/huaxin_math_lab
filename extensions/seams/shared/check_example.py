"""Completely enumerate the four-column board and all matchings of its six holes."""
from itertools import combinations

ROWS = ("..BB", "BWWB", "BWWB", ".WWW", ".WWB", "BWWB", "BWWB", "..BB")


def matchings(cells):
    if not cells:
        yield ()
        return
    a, *tail = cells
    yield from matchings(tail)
    for i,b in enumerate(tail):
        for rest in matchings(tail[:i]+tail[i+1:]):
            yield ((a,b),)+rest


def main():
    black,white,free = (set(i for i,c in enumerate("".join(ROWS)) if c==s) for s in "BW.")
    assert len(black)==len(white)==13 and len(free)==6
    goals=[]
    for x in range(4):
        for y in range(8):
            for dx,dy,n in [(1,0,4),(1,1,4),(1,-1,4),(0,1,7)]:
                if 0 <= x+(n-1)*dx < 4 and 0 <= y+(n-1)*dy < 8:
                    goals.append({4*(y+t*dy)+x+t*dx for t in range(n)})
    assert len(goals)==26 and not any(g<=black for g in goals)
    left,right=set(),set()
    for g in goals:
        if g & white: continue
        side = left if min(g)//4 + max(g)//4 < 8 else right
        side.add(frozenset(g&free))
    assert left==set(map(frozenset,[[0,1],[0,12,16]]))
    assert right==set(map(frozenset,[[28,29],[12,16,28]]))
    possible = [p for p in matchings(sorted(free))
                if all(any(set(edge)<=g for edge in p) for g in left | right)]
    assert possible==[((0,1),(12,16),(28,29))]
    print("26 geometric goals; 4 live; 13 rounds; unique protective matching:",possible[0])


if __name__=="__main__":
    main()
