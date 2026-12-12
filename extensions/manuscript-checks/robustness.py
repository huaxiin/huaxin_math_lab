"""Exact projection minima, two missing cells, and four-row interface games."""
from functools import cache
from itertools import combinations, product


COLUMNS = range(4)
# A line is recorded from its lowest row.  Each cell has two bits for its
# multiplicity, at most three (one horizontal and two diagonal directions).
LINES = tuple(sum(1 << (2 * (4 * row + c)) for c, row in enumerate(rows))
              for rows in ((0, 0, 0, 0), (0, 1, 2, 3), (3, 2, 1, 0)))
STARTS = [(size, sum(lines)) for size in range(1, 4)
          for lines in combinations(LINES, size)]


def projection(columns, limit, *, extra=0, budget=None):
    """Minimum union on selected columns, optionally limiting crowded cells.

    A crowded cell has multiplicity at least three, with `extra` added on
    omitted columns only. The state records the next three rows and how many
    crowded cells were emitted earlier. After three empty steps the window
    is empty, so longer gaps cannot improve any minimum.
    """
    @cache
    def row_cost(row):
        degrees = [(row >> (2 * c)) & 3 for c in COLUMNS]
        area = sum(degrees[c] > 0 for c in columns)
        crowded = sum(d + (0 if c in columns else extra) >= 3
                      for c, d in enumerate(degrees))
        return area, crowded

    levels = [{} for _ in range(limit + 1)]
    levels[0][0, 0] = 0

    def insert(dest, window, crowded, cost):
        area, more = row_cost(window & 255)
        if budget is not None:
            crowded += more
            if crowded > budget:
                return
        key = (window >> 8, crowded)
        dest[key] = min(dest.get(key, float('inf')), cost + area)

    result = []
    for n, layer in enumerate(levels):
        for _ in range(3):
            for (window, crowded), cost in list(layer.items()):
                if window:
                    insert(layer, window, crowded, cost)
        result.append(min(cost for (window, _), cost in layer.items() if not window))
        for (window, crowded), cost in layer.items():
            for size, lines in STARTS:
                if n + size <= limit:
                    insert(levels[n + size], window + lines, crowded, cost)
    return result


def check_geometry():
    minima = []
    for width in range(5):
        tables = [projection(cols, 9) for cols in combinations(COLUMNS, width)]
        minima.append(list(map(min, zip(*tables))))
    assert minima[4] == [0, 4, 7, 9, 11, 13, 14, 16, 18, 19]
    assert minima[3] == [0, 3, 5, 6, 7, 9, 10, 11, 12, 13]
    for width, row in enumerate(minima):
        print(f'{width} columns: {row}')

    # Greedily combine consecutive starts in a column into pairs of windows.
    # Their intersections have length six, singles have length seven. Unit
    # right ends are separated by at least two, giving 2v + 4p cells for v
    # units in p columns. For h <= 6 horizontal/diagonal lines this covers
    # every Hall subfamily even after deleting two arbitrary cells.
    for h, p in product(range(7), range(5)):
        if h or p:
            assert 4*p + minima[4-p][h] >= 2*h + 2

    # With at least seven short lines in a family of size <= 9, leave the
    # at most two verticals ungrouped. For h <= 6 the same bound holds as
    # 6p + v >= 4p + 2v. The only potential exceptions have nine labels.
    exceptions = []
    for h in range(7, 10):
        for v in range(10-h):
            for p in range(min(v, 1), v+1):
                area = 6*p + v + minima[4-p][h]
                if area < 2*(h+v) + 2:
                    assert area == 19
                    exceptions.append((h, v, p))
    assert exceptions == [(7, 2, 1), (8, 1, 1), (9, 0, 0)]

    # If no free cell lies on three targets, these cases also have area >=20.
    # A 19-cell union requires all omitted-column hits inside the vertical
    # union. For two verticals the starts must be consecutive, hence only
    # two end cells can contribute to the crowded count besides the holes.
    assert projection(COLUMNS, 9, budget=2)[9] == 20
    for cols in combinations(COLUMNS, 3):
        assert projection(cols, 8, extra=1, budget=2)[8] >= 13
        assert projection(cols, 7, extra=2, budget=4)[7] >= 12
    print('Two missing cells: eight targets, or nine without a free triple, admit pairs.')


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def goals(bottom, top, columns):
    """Seam bit 1 assigns the 2+2 diagonal to the lower tile, bit 0 to the upper."""
    edges = [15 << (4*r) for r in range(4)]
    edges.extend(0x1111 << c for c in COLUMNS if columns & (1 << c))
    for bit, order in ((1, range(4)), (2, range(3, -1, -1))):
        for start in range(-2, 3):
            if start == -2 and bottom & bit:
                continue
            if start == 2 and not top & bit:
                continue
            edges.append(sum(1 << (4*(start+j) + c) for j, c in enumerate(order)
                             if 0 <= start+j < 4))
    return tuple(sorted(edges))


@cache
def defended(edges, empty):
    """Black to move, with each live edge reduced to its empty cells."""
    if not edges:
        return True
    if any(edge.bit_count() < 2 for edge in edges):
        return False
    active = 0
    for edge in edges:
        active |= edge
    # All free cells outside the union have the same effect, represented by 0.
    moves = list(bits(active))
    if len(moves) < empty:
        moves.append(0)
    for black in moves:
        live = [edge & ~black for edge in edges]
        forced = {edge for edge in live if edge.bit_count() == 1}
        if len(forced) > 1:
            return False
        replies = forced or bits(active ^ black)
        # A white move outside the active set is dominated by any active reply.
        if not any(defended(tuple(sorted(g for g in live if not g & white)), empty - 2)
                   for white in replies):
            return False
    return True


def check_tiles():
    maximal = {
        (0, 0): {0}, (3, 3): {0}, (3, 0): {15},
        (1, 1): {2, 8}, (2, 2): {1, 4},
        (1, 0): {11, 13, 14}, (3, 1): {11, 13, 14},
        (2, 0): {7, 11, 13}, (3, 2): {7, 11, 13},
    }
    allowed = {}
    for bottom, top in product(COLUMNS, repeat=2):
        good = set()
        for mask in sorted(range(16), key=int.bit_count):
            # Downward closure permits rejection after any failed deletion.
            if all(mask ^ bit in good for bit in bits(mask)):
                if defended(goals(bottom, top, mask), 16):
                    good.add(mask)
        expected = maximal.get((bottom, top), set())
        assert good == {m for m in range(16) if any(m & ~s == 0 for s in expected)}
        allowed[bottom, top] = good
        defended.cache_clear()

    # A vertical seven contains exactly one aligned four-row tile. For a
    # fixed column a single loop works at every height. For <=3 windows,
    # propagate all sets of feasible seam states, allowing arbitrary gaps.
    for c in COLUMNS:
        assert any(1 << c in allowed[i, i] for i in COLUMNS)
    pending = [(frozenset(COLUMNS), 0)]
    seen = set(pending)
    while pending:
        states, used = pending.pop()
        for mask in range(16):
            total = used + mask.bit_count()
            if total > 3:
                continue
            following = frozenset(y for x in states for y in COLUMNS if mask in allowed[x, y])
            assert following
            if (following, total) not in seen:
                seen.add((following, total))
                pending.append((following, total))
    print('Four-row interfaces: all 256 cases, one column and up to three windows verified.')


if __name__ == '__main__':
    check_geometry()
    check_tiles()
