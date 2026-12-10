"""Check the six-vacancy obstructions and the sharp tail family. Python 3.10+."""
from functools import lru_cache
from itertools import combinations, permutations


def perfect_matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *others = vertices
    for partner in others:
        pair = (1 << first) | (1 << partner)
        for tail in perfect_matchings([v for v in others if v != partner]):
            yield (pair, *tail)


def image(family, perm):
    return tuple(sorted(sum(1 << perm[i] for i in range(6) if edge & (1 << i))
                        for edge in family))


def defensible(family):
    @lru_cache(None)
    def defend(black, white):
        if any(black & edge == edge for edge in family):
            return False
        if black | white == 63:
            return True
        free = [1 << v for v in range(6) if not (black | white) & (1 << v)]
        if black.bit_count() == white.bit_count():
            return all(defend(black | cell, white) for cell in free)
        return any(defend(black, white | cell) for cell in free)

    return defend(0, 0)


def classification():
    matchings = list(perfect_matchings(list(range(6))))
    partitions = [1 | (1 << i) | (1 << j) for i, j in combinations(range(1, 6), 2)]
    witnesses = [
        sum(1 << i for i, m in enumerate(matchings) if any(p & t == p for p in m))
        for t in partitions
    ]
    assert len(matchings) == 15 and len(partitions) == 10
    possible = []
    for subset in range(1024):
        surviving = (1 << 15) - 1
        for i, mask in enumerate(witnesses):
            if subset & (1 << i):
                surviving &= mask
        possible.append(bool(surviving))
    minimal = {s for s in range(1024) if not possible[s] and all(
        possible[s ^ (1 << i)] for i in range(10) if s & (1 << i))}
    group = list(permutations(range(6)))
    seen = set()
    cores = {4: set(), 5: set()}
    for s in sorted(minimal):
        if s in seen:
            continue
        sides = [t for i, t in enumerate(partitions) if s & (1 << i)]
        orbit = set()
        for p in group:
            faces = [f if f & 1 else 63 ^ f for f in image(sides, p)]
            orbit.add(sum(1 << partitions.index(f) for f in faces))
        assert orbit <= minimal
        seen.update(orbit)
        print(f"Unoriented obstruction with {len(sides)} partitions, orbit size {len(orbit)}")
        for flip in range(1 << len(sides)):
            family = tuple(sorted(t ^ (63 if flip & (1 << i) else 0)
                                  for i, t in enumerate(sides)))
            canonical = min(image(family, p) for p in group)
            if defensible(canonical):
                cores[len(sides)].add(canonical)
    assert seen == minimal and len(minimal) == 87
    assert [len(cores[n]) for n in (4, 5)] == [2, 6]
    for n in (4, 5):
        for family in sorted(cores[n]):
            print("  " + " ".join("".join(str(i) for i in range(6) if e & (1 << i))
                                  for e in family))
    forced = (0b000011, 0b001101, 0b010110)  # 01,023,124
    assert defensible(forced)
    assert not any(all(any(pair & t == pair for pair in m) for t in forced) for m in matchings)


def targets(h):
    for y in range(h):
        for dy in (-1, 0, 1):
            if 0 <= y + 3 * dy < h:
                yield {4*(y + x*dy) + x for x in range(4)}
        if y + 7 <= h:
            for x in range(4):
                yield {4*(y+j) + x for j in range(7)}


def tail(m, extra):
    base = ["BBW.", ".B..", "B.WB", "BWBB", "BWW.", "WWWB", "WWWB"]
    padding = ["BBWW", "WWBB"][:extra]
    rows = base + padding + ["WWWW", "BB..", "WBBB"] * m
    board = "".join(rows)
    assert board.count("B") == board.count("W") == 11 + 2*extra + 5*m
    assert board.count(".") == 6 + 2*m
    residual = {frozenset(i for i in g if board[i] == ".")
                for g in targets(len(rows)) if all(board[i] != "W" for i in g)}
    special = [{4,6,7}, {4,9,19}, {3,6,9}, {3,7,19}]
    pair_rows = [7 + extra + 3*j + 1 for j in range(m)]
    expected = special + [{4*y+2, 4*y+3} for y in pair_rows]
    assert residual == set(map(frozenset, expected))
    assert board.count("W") + m + 1 == 2*len(rows) - 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    classification()
    for extra in range(3):
        for m in range(13):
            tail(m, extra)
    print("Verified 39 ordinary four-column boards and all 9 defensible minimal six-hole obstructions.")
