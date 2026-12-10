"""Zero-additional-hole gluing of the 12 reflected, previously certified blocks."""
from itertools import product
from pathlib import Path
import sys


def ordinary(lo, hi):
    for y in range(lo, hi):
        for slope in (-1, 0, 1):
            segment = frozenset((x, y + x*slope) for x in range(4))
            if all(lo <= r < hi for _, r in segment):
                yield segment
        if y+7 <= hi:
            for x in range(4):
                yield frozenset((x, y+j) for j in range(7))


def translate(piece, offset):
    return frozenset((x, y+offset) for x,y in piece)


def catalog(extensions):
    sys.path.insert(0, str(extensions))
    from verify_extensions import targets
    from verify_period8 import local_goals
    states = {}
    for n, col, row in [(7,1,0), (8,1,0), (8,0,1)]:
        base = targets(7,7,7) if n == 7 else local_goals(col,row)
        for horizontal, vertical in product([False,True], repeat=2):
            def reflect(x,y):
                return (3-x if horizontal else x, n-1-y if vertical else y)
            c,r = reflect(col,row)
            states[n,c,r] = {frozenset(reflect(x,y) for x,y in g) for g in base}
    return states


def missing(a,b,templates):
    n,c,r = a
    m,d,s = b
    holes = {(c,r),(d,n+s)}
    targets = templates[a] | {translate(g,n) for g in templates[b]}
    return {g for g in ordinary(0,n+m)
            if not holes & g and not any(p <= g for p in targets)}


def predicted(a,b):
    n,c,r = a
    m,d,s = b
    upper_hole_a = 2*r > n-1
    upper_hole_b = 2*s > m-1
    if upper_hole_a == upper_hole_b:
        return c == d
    if not upper_hole_a:  # both holes are away from the seam
        return False
    return c in (1,2) or d in (1,2) or c == d


def main():
    here = Path(__file__).resolve()
    extensions = here.parents[2]
    templates = catalog(extensions)
    assert len(templates)==12
    good = []
    for a,b in product(templates,repeat=2):
        allowed = not missing(a,b,templates)
        if predicted(a,b)!=allowed:
            raise AssertionError((a,b,allowed))
        if allowed:
            good.append((a,b))
    print(f"Verified all {len(templates)**2} ordered seams; "
          f"{len(good)} need no additional forbidden square.")
    for a in templates:
        n,c,r=a
        g=frozenset((x,r) for x in range(4))
        if any(p<=g for p in templates[a]):
            raise AssertionError(("missing row obstruction", a))
    print("Each block has an uncovered row of its own if all forbidden squares are removed.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
