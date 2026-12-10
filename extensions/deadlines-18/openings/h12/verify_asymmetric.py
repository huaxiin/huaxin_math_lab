"""Replay the asymmetric six-row openings and check all crossing targets."""
from functools import lru_cache
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
FULL = (1 << 24) - 1


def ordinary(height):
    lines = [{4*(y + x*dy)+x for x in range(4)}
             for y in range(height) for dy in (-1, 0, 1) if 0 <= y+3*dy < height]
    lines += [{4*(y+j)+x for j in range(7)} for x in range(4) for y in range(height-6)]
    return lines


def cap(lengths):
    def at(x, distance):
        return 4*(5-distance) + x
    return ordinary(6) + [
        {at(x, t) for t in range(n)} for x,n in enumerate(lengths)
    ] + [
        {at(2,0), at(1,1), at(0,2)},
        {at(1,0), at(2,1), at(3,2)},
        {at(1,0), at(0,1)},
    ]


def bits(mask):
    while mask:
        p = mask & -mask
        yield p
        mask -= p


def run(text, lengths, clocks, openings):
    lines = iter(text.splitlines())
    code = sum(n * 10**x for x,n in enumerate(lengths))
    k,q = clocks
    assert next(lines) == f"H6 {code} {k} {q}"
    goals = [sum(1 << v for v in g) for g in cap(lengths)]
    assert all((g & z).bit_count() <= 1 for i,g in enumerate(goals) for z in goals[:i])
    roots, nodes = {}, {}
    for line in lines:
        parts = line.split()
        if parts[0] == 'root':
            b,w = map(int,parts[1:])
            assert b not in roots and 0 <= w < 24 and b != w
            roots[b] = w
        else:
            b,w,*responses = map(int,parts)
            assert (b,w) not in nodes
            nodes[b,w] = responses
    assert roots.keys() == openings

    @lru_cache(None)
    def matching(residual):
        # Each pair can cover at most one cap target. Give every target two slots.
        if sum(g.bit_count() < 2 for g in residual):
            return False
        owners = {}
        slots = sorted(residual, key=int.bit_count) * 2
        def assign(i, seen):
            for p in bits(slots[i]):
                if p in seen: continue
                seen.add(p)
                if p not in owners or assign(owners[p],seen):
                    owners[p] = i
                    return True
            return False
        return all(assign(i,set()) for i in range(len(slots)))

    visited = set()
    branches = 0
    @lru_cache(None)
    def visit(black,white):
        nonlocal branches
        rounds = black.bit_count()
        assert rounds == white.bit_count() and not black & white
        free = FULL ^ (black|white)
        remaining = tuple(g & free for g in goals if not g & white)
        assert all(e.bit_count() >= 2 for e in remaining)
        if (black,white) not in nodes:
            assert rounds + len(remaining) <= q and matching(remaining)
            return
        visited.add((black,white))
        assert rounds < q
        if rounds >= k:
            assert matching(remaining)
        replies = nodes[black,white]
        assert len(replies) == free.bit_count()
        for b,w in zip(bits(free),replies):
            assert 0 <= w < 24
            wb = 1 << w
            assert wb != b and wb & free
            visit(black | b,white | wb)
            branches += 1
    for b,w in roots.items():
        visit(1 << b,1 << w)
    assert len(visited)==len(nodes)
    print(f"shape {code}, {clocks}: {len(roots)} roots, {visit.cache_info().misses} positions, {branches} replies")
    return roots


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    lengths_a, lengths_b = (5,3,4,4), (3,5,4,4)
    def flip(v):
        y,x = divmod(v,4)
        return (11-y)*4+x
    local = cap(lengths_a) + [{flip(v) for v in g} for g in cap(lengths_b)]
    assert all(any(p <= goal for p in local) for goal in ordinary(12))
    with ZipFile(ROOT/'asymmetric_caps.zip') as z:
        first = run(z.read('first.cap').decode(),lengths_a,(4,9),{9,13})
        run(z.read('other.cap').decode(),lengths_b,(5,10),set(range(24)))
    covered={4*y+x for v in first for y in (v//4,11-v//4) for x in (v%4,3-v%4)}
    assert covered == {9,10,13,14,33,34,37,38}
    assert max(4+10,5+9) == 14
    print("Additional root set:", sorted(covered))
    return covered


if __name__ == '__main__':
    main()
