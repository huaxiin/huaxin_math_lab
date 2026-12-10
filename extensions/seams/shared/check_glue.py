"""Exact matching searches and the ordinary four-column goal geometry."""
from functools import lru_cache
from itertools import combinations


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def union(masks):
    out = 0
    for mask in masks:
        out |= mask
    return out


def minimal(goals):
    kept = []
    for g in sorted(set(goals), key=lambda g: (g.bit_count(), g)):
        if not any(g & k == k for k in kept):
            kept.append(g)
    return tuple(kept)


@lru_cache(maxsize=80000)
def pairing(goals):
    if not goals:
        return ()
    if goals[0].bit_count() < 2:
        return None
    owners = {}
    def augment(slot, seen):
        for endpoint in bits(goals[slot//2]):
            if endpoint in seen:
                continue
            seen.add(endpoint)
            previous = owners.get(endpoint)
            if previous is None or augment(previous, seen):
                owners[endpoint] = slot
                return True
        return False
    if all(augment(slot,set()) for slot in range(2*len(goals))):
        assigned = [0]*len(goals)
        for endpoint,slot in owners.items():
            assigned[slot//2] |= endpoint
        return tuple(assigned)
    # A solution without a shared witness would supply the distinct
    # endpoints sought above. Try every pair capable of covering two goals.
    shared = {a|b for g,h in combinations(goals,2)
              for a,b in combinations(bits(g&h),2)}
    for pair in sorted(shared):
        rest = minimal(g & ~pair for g in goals if g & pair != pair)
        solution = pairing(rest)
        if solution is not None:
            return (pair,) + solution
    return None


def check_match(goals, match, free):
    if match is None:
        return
    for p in match:
        assert p.bit_count() == 2 and p & free == p
        free ^= p
    assert all(any(p & g == p for p in match) for g in goals)


def all_global_matchings(vertices):
    if not vertices:
        yield ()
        return
    u, *tail = vertices
    yield from all_global_matchings(tail)
    for i, v in enumerate(tail):
        for rest in all_global_matchings(tail[:i] + tail[i+1:]):
            yield (u | v,) + rest


def targets(h):
    for y in range(h):
        for x in range(4):
            for dx, dy, size in [(1,0,4),(1,1,4),(1,-1,4),(0,1,7)]:
                if 0 <= x+(size-1)*dx < 4 and 0 <= y+(size-1)*dy < h:
                    rows = [y+i*dy for i in range(size)]
                    mask = sum(1 << (4*r+x+i*dx) for i,r in enumerate(rows))
                    yield min(rows)+max(rows), mask
