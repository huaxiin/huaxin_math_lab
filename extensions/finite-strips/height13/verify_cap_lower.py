"""Verify sharp lower bounds on the time to a protective pairing on two end blocks.
Python 3.10+, standard library. The origin row is the outer edge, opposite the seam.
"""
from functools import lru_cache


def points(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def goals(height):
    def cells(coords):
        return sum(1 << (4*y+x) for x, y in coords)
    regions = {cells((x, y+s*x) for x in range(4)) for y in range(height)
               for s in (-1, 0, 1) if 0 <= y+3*s < height}
    regions.update(cells((x,height-1-t) for t in range(4)) for x in range(4))
    for shape in (((2,0),(1,1),(0,2)), ((1,0),(2,1),(3,2)), ((1,0),(0,1))):
        regions.add(cells((x,height-1-t) for x,t in shape))
    # A seven-cell column in the 7-row cap already contains its four-cell cap target.
    if any((a & b).bit_count() > 1 for a in regions for b in regions if a != b):
        raise ValueError("linear-family matching test is not exact here")
    return tuple(sorted(regions))


def pairable(active, free):
    """Two free representatives per active target, with all representatives distinct."""
    if 2*len(active) > free.bit_count():
        return False
    slots = sorted(active, key=int.bit_count) * 2
    owner = {}
    def augment(slot, seen):
        for b in points(slots[slot]):
            if b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b], seen):
                owner[b] = slot
                return True
        return False
    return all(augment(i, set()) for i in range(len(slots)))


def verify(height, deadline, opening):
    board = (1 << (4*height))-1
    targets = goals(height)
    states = 0
    @lru_cache(None)
    def can_delay(black, white):
        # At a full round boundary, try to force the claimed White deadline to fail.
        nonlocal states
        states += 1
        free = board & ~(black | white)
        active = [g & free for g in targets if not g & white]
        if any(not g for g in active):
            return True
        if pairable(active, free):
            return False
        if white.bit_count() >= deadline:
            return True
        urgent = 0
        score = {b:0 for b in points(free)}
        for g in active:
            if g.bit_count() == 1:
                return True
            if g.bit_count() == 2:
                if urgent & g:
                    # Black takes a shared endpoint, threatening two immediate wins.
                    return True
                urgent |= g
            for b in points(g):
                score[b] += 120 // g.bit_count()**2
        for b in sorted(score, key=lambda p: (bool(urgent&p),score[p]), reverse=True):
            if attacks(b, black, white, free, active, score):
                return True
        return False

    def attacks(b, black, white, free, active, score):
        threats = {g ^ b for g in active if g & b and g.bit_count()==2}
        # All other White moves leave a free singleton, which rules out a pairing
        # and permits an immediate Black win. Two different singletons suffice.
        if len(threats)>1 or any(g==b for g in active):
            return True
        replies = list(threats) if threats else sorted(points(free ^ b),key=score.get,reverse=True)
        return all(can_delay(black|b,white|w) for w in replies)

    start = 1 << opening
    score = {b:0 for b in points(board)}
    if not attacks(start, 0, 0, board, targets, score):
        raise ValueError("Black opening did not refute the deadline")
    print(f"Cap {height}, first Black cell {opening}: no guarantee by round {deadline}; "
          f"{states} distinct positions searched.")


if __name__ == "__main__":
    verify(6,4,17)
    verify(7,5,25)
