"""Exact pairing and hitting clocks on the 14 remaining central cells.

Run after checking the geometry in central-first.json. No strategy data or C++
are used to solve the games here. A test starts immediately after Black/White 1.
"""
import json
from functools import cache
from pathlib import Path


def bits(m):
    while m:
        yield m & -m
        m &= m - 1


def can_pair(edges, used=0):
    if not edges:
        return True
    first, *tail = edges
    for p in bits(first & ~used):
        for q in bits(first & ~used & (p - 1)):
            if can_pair(tail, used | p | q):
                return True
    return False


def decide(goals, black, white, limit, hit):
    blank = ((1 << 16) - 1) ^ (black | white)
    residual = {g & blank for g in goals if not g & white}
    lines = tuple(sorted(e for e in residual if not any(f != e and f & e == f for f in residual)))
    assert all((e & f).bit_count() <= 1 for i, e in enumerate(lines) for f in lines[:i])

    @cache
    def game(b, w):
        holes = blank ^ (b | w)
        live = [e & holes for e in lines if not e & w]
        if not live:
            return True
        if any(e.bit_count() < 2 for e in live):
            return False
        if not hit and 2 * len(live) <= holes.bit_count():
            if can_pair(sorted(live, key=int.bit_count)):
                return True
        if w.bit_count() == limit:
            return False
        return all(any(game(b | p, w | q) for q in bits(holes ^ p)) for p in bits(holes))

    return game(0, 0)


def main():
    data = json.loads(Path(__file__).with_name('central-first.json').read_text())
    caps = {6:(5,10), 7:(6,11), 8:(9,13), 9:(16,18)}
    classes = {}
    for idx, record in data.items():
        args = record['family'], 1 << record['black'], 1 << record['white']
        assert not decide(*args, 4, False) and decide(*args, 5, False)
        assert not decide(*args, 6, True)
        # A protected matching persists through the seventh round, when the
        # finite component fills. All original goals must then contain White.
        clocks = [caps[record['cut']], (5,7), caps[19-record['cut']-4]]
        upper = 1 + sum(q for k,q in clocks) - min(q-k for k,q in clocks)
        classes.setdefault(upper, []).append(int(idx))
    truth = {30:[28,31,32,35,40,43,44,47], 34:[24,27,36,39,48,51]}
    assert {u:sorted(xs) for u,xs in classes.items()} == truth
    print('All central residuals have exact clocks (5,7). Global first-move bounds:', truth)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main()
