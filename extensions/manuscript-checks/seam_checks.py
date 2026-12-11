"""Enumerate the minimal white transversals of a seam and check Black's replies."""
from collections import Counter
from pathlib import Path
import sys


def point(column, row):
    return 1 << (4 * (row + 6) + column)


def seam(strong=False):
    diagonals = [
        sum(point(column, start + (column if slope == 1 else 3-column)) for column in range(4))
        for slope in (-1, 1) for start in (-3, -2, -1)
    ]
    length, starts = (4, (-3, -1)) if strong else (7, range(-6, 0))
    return diagonals + [sum(point(c, r+i) for i in range(length))
                        for c in range(4) for r in starts]


def minimal_transversals(goals, budget):
    seen = set()
    result = set()
    def visit(chosen):
        if chosen in seen:
            return
        seen.add(chosen)
        remaining = [g for g in goals if not g & chosen]
        if not remaining:
            if all(any((g & chosen) == p for g in goals) for p in bits(chosen)):
                result.add(chosen)
            return
        if chosen.bit_count() < budget:
            for p in bits(min(remaining, key=int.bit_count)):
                visit(chosen | p)
    visit(0)
    return result


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def main():
    goals = seam()
    small = minimal_transversals(goals, 7)
    counts = Counter(t.bit_count() for t in small)
    horizontal = [point(c,r) | point(c+1,r) for r in range(-6,6) for c in (0,2)]
    first = point(1,-1)
    coordinates = [((1,-2),(3,-2)), ((0,-2),(3,-1)), ((2,-1),(0,0)),
                   ((1,0),(2,0)), ((2,-2),(3,0)), ((0,-1),(3,1)), ((3,-3),(0,2))]
    pairs = [point(*x) | point(*y) for x,y in coordinates]
    assert counts == {4:2, 5:16, 6:374, 7:2732}, counts
    occupied = first
    for pair in pairs:
        assert not occupied & pair and pair.bit_count() == 2
        occupied |= pair
    assert all(t & first or any(t & p == p for p in pairs) for t in small if t.bit_count()<=6)
    assert all(any(t & p == p for p in horizontal) for t in small if t.bit_count()<=5)
    strong = seam(True)
    assert all(any(e & g == e for e in strong) for g in goals)
    print('Minimal transversals by size:', sorted(counts.items()), flush=True)
    if len(sys.argv)>1:
        folder = Path(sys.argv[1])
        for name, values in [('seam', small), ('strong', minimal_transversals(strong,7))]:
            (folder/(name+'.dat')).write_text(''.join(f'{x}\n' for x in sorted(values)))


if __name__ == '__main__':
    main()
