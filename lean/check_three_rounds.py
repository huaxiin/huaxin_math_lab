"""Count the (Maker set, Breaker set) positions admitting a three-round pairing.

Run with Python 3.8 or later. This independent check uses only the standard
library. It builds the board from coordinates and does not read a search tree.
Cell (column, row) has number 4*row + column; row zero is the bottom row.
"""

from itertools import combinations
from math import comb

WIDTH = 4
HEIGHT = 11
CELLS = tuple(range(WIDTH * HEIGHT))


def cell(x, y):
    return WIDTH * y + x


def transverse_goals():
    """Every full row and both orientations of diagonals across all four columns."""
    rows = [tuple(cell(x, y) for x in range(WIDTH)) for y in range(HEIGHT)]
    diagonals = []
    for low in range(HEIGHT - WIDTH + 1):
        diagonals.append(tuple(cell(x, low + x) for x in range(WIDTH)))
        diagonals.append(tuple(cell(x, low + WIDTH - 1 - x) for x in range(WIDTH)))
    return rows + diagonals


def vertical_goals():
    return [[tuple(cell(x, low + i) for i in range(7))
             for low in range(HEIGHT - 7 + 1)] for x in range(WIDTH)]


def live_goals(breaker, transverse, vertical):
    """Breaker stones kill edges. Keep vertical windows grouped by column."""
    rows_and_diagonals = [g for g in transverse if breaker.isdisjoint(g)]
    columns = [[g for g in col if breaker.isdisjoint(g)] for col in vertical]
    return rows_and_diagonals, [col for col in columns if col]


def possible_breaker_sets(transverse, vertical):
    """A transverse edge and one live window per active column need distinct pairs."""
    for triple in combinations(CELLS, 3):
        lines, columns = live_goals(set(triple), transverse, vertical)
        if len(lines) + len(columns) <= 19:
            yield triple


def assign_two_endpoints_per_line(lines, unavailable):
    """A bipartite matching saturating two copies of each transverse target.

    Both copies have the same neighbors, the still available cells of the line.
    Find an augmenting path for each copy. On success all chosen endpoints are
    distinct, and the two endpoints assigned to a line form its protecting pair.
    """
    neighbors = [tuple(v for v in g if v not in unavailable) for g in lines]
    if any(len(n) < 2 for n in neighbors):
        return False
    neighbors.sort(key=len)
    # Copy i corresponds to target i//2.
    owner = [-1] * len(CELLS)

    def augment(i, seen):
        for v in neighbors[i // 2]:
            if v in seen:
                continue
            seen.add(v)
            if owner[v] == -1 or augment(owner[v], seen):
                owner[v] = i
                return True
        return False

    return all(augment(i, set()) for i in range(2 * len(lines)))


def feasible_vertical_pairs(maker, lines, common):
    """With exactly 19 pairs, the five vertical windows must share one pair."""
    for a, b in combinations(common, 2):
        if a not in maker and b not in maker:
            if assign_two_endpoints_per_line(lines, maker | {a, b}):
                yield a, b


def main():
    transverse = transverse_goals()
    vertical = vertical_goals()
    assert len(transverse) == 27 and sum(map(len, vertical)) == 20
    patterns = list(possible_breaker_sets(transverse, vertical))
    assert patterns == [(16, 23, 25), (17, 23, 24), (18, 20, 27), (19, 20, 26)]

    total = 0
    for pattern in patterns:
        breaker = set(pattern)
        lines, columns = live_goals(breaker, transverse, vertical)
        assert len(lines) == 18 and len(columns) == 1 and len(columns[0]) == 5
        common = sorted(set.intersection(*(set(g) for g in columns[0])))
        assert len(common) == 3
        # Every line here is live, so it already excludes all Breaker cells.
        if pattern == (16, 23, 25):
            assert list(feasible_vertical_pairs({0, 1, 8}, lines, common)) == [(18, 26)]
        allowed = sorted(set(CELLS) - breaker)
        feasible = 0
        for triple in combinations(allowed, 3):
            options = feasible_vertical_pairs(set(triple), lines, common)
            if next(options, None) is not None:
                feasible += 1
        assert feasible == 9677
        print(f"Breaker {pattern}: {feasible} / {comb(len(allowed), 3)} Maker sets")
        total += feasible
    assert total == 38708
    print(f"{total} distinct positions (orders of play ignored)")


if __name__ == "__main__":
    main()
