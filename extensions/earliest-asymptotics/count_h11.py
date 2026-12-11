"""Count three-round positions on the 4-by-11 tile using Hall's theorem.

Run with Python 3.10 or later. Cells are numbered 4 * row + column.
The calculation uses only the board geometry and Python's standard library.
"""

from itertools import combinations
from math import comb


WIDTH = 4
HEIGHT = 11
CELLS = range(WIDTH * HEIGHT)


def check(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: expected {expected}, found {actual}")


def cell_mask(cells):
    """Encode a sequence of distinct cells as a bit mask."""
    return sum(1 << cell for cell in cells)


def targets():
    transverse = [
        cell_mask(WIDTH * row + col for col in range(WIDTH))
        for row in range(HEIGHT)
    ]
    for row in range(HEIGHT - WIDTH + 1):
        transverse.extend(
            cell_mask(WIDTH * (row + step) + col
                      for step, col in enumerate(columns))
            for columns in (range(WIDTH), reversed(range(WIDTH)))
        )
    vertical = [
        [cell_mask(WIDTH * (row + step) + col for step in range(7))
         for row in range(HEIGHT - 7 + 1)]
        for col in range(WIDTH)
    ]
    return transverse, vertical


def candidate_white_supports(transverse, vertical):
    """Each live transverse line and each live column need distinct pairs."""
    candidates = set()
    for white in combinations(CELLS, 3):
        occupied = cell_mask(white)
        lines = sum(line & occupied == 0 for line in transverse)
        columns = sum(any(line & occupied == 0 for line in column)
                      for column in vertical)
        if lines + columns <= 19:
            candidates.add(white)
    return candidates


def reflection_orbit(white):
    orbit = set()
    for flip_rows in (False, True):
        for flip_cols in (False, True):
            reflected = []
            for cell in white:
                row, col = divmod(cell, WIDTH)
                if flip_rows:
                    row = HEIGHT - 1 - row
                if flip_cols:
                    col = WIDTH - 1 - col
                reflected.append(WIDTH * row + col)
            orbit.add(tuple(sorted(reflected)))
    return orbit


def live_targets(white, transverse, vertical):
    occupied = cell_mask(white)
    lines = [line for line in transverse if line & occupied == 0]
    windows = [line for column in vertical for line in column
               if line & occupied == 0]
    check(len(lines), 18, "live transverse lines")
    check(len(windows), 5, "live vertical windows")
    common = set(CELLS)
    for window in windows:
        common.intersection_update(cell for cell in CELLS
                                   if window & (1 << cell))
    pairs = list(combinations(sorted(common), 2))
    check(pairs, [(18, 22), (18, 26), (22, 26)], "vertical choices")
    return lines, pairs


def hall_bounds(lines, pairs):
    """Compute black-stone limits on neighborhoods for each reserved pair.

    Each transverse line needs two distinct representatives. For line subset
    S, let U be the union of its cells minus the reserved vertical pair.
    At most |U| - 2|S| black stones may belong to U. Limits of three or more
    are automatic. If multiple subsets give the same U, keep its lowest limit.
    """
    bounds = [{} for _ in pairs]
    pair_masks = [cell_mask(pair) for pair in pairs]
    unions = [0] * (1 << len(lines))
    for subset in range(1, len(unions)):
        first = subset & -subset
        union = unions[subset ^ first] | lines[first.bit_length() - 1]
        unions[subset] = union
        demand = 2 * subset.bit_count()
        for pair_mask, limits in zip(pair_masks, bounds):
            available = union & ~pair_mask
            limit = available.bit_count() - demand
            if limit < limits.get(available, 3):
                limits[available] = limit
    return bounds


def triples_by_cell(white):
    """Bit i identifies the i-th lexicographic triple outside white."""
    triples = combinations(sorted(set(CELLS) - set(white)), 3)
    by_cell = [0] * len(CELLS)
    for index, triple in enumerate(triples):
        bit = 1 << index
        for cell in triple:
            by_cell[cell] |= bit
    return by_cell


def violating_triples(available, limit, by_cell, all_triples):
    """Return triples containing more than 'limit' cells in 'available'."""
    if limit < 0:
        return all_triples
    # Entry k accumulates triples containing at least k+1 cells scanned.
    at_least = [0] * (limit + 1)
    while available:
        first = available & -available
        available ^= first
        containing = by_cell[first.bit_length() - 1]
        for k in range(limit, 0, -1):
            at_least[k] |= at_least[k - 1] & containing
        at_least[0] |= containing
    return at_least[limit]


def black_families(white, lines, pairs):
    by_cell = triples_by_cell(white)
    all_triples = (1 << comb(len(CELLS) - len(white), 3)) - 1
    families = []
    for (a, b), limits in zip(pairs, hall_bounds(lines, pairs)):
        family = all_triples & ~(by_cell[a] | by_cell[b])
        for available, limit in limits.items():
            rejected = violating_triples(
                available, limit, by_cell, all_triples
            )
            family &= ~rejected
        families.append(family)
    return families


def intersection_counts(families):
    counts = {}
    for size in range(1, len(families) + 1):
        for selected in combinations(range(len(families)), size):
            common = families[selected[0]]
            for index in selected[1:]:
                common &= families[index]
            label = "".join("ABC"[i] for i in selected)
            counts[label] = common.bit_count()
    return counts


def main():
    transverse, vertical = targets()
    white = (16, 23, 25)
    orbit = reflection_orbit(white)
    check(candidate_white_supports(transverse, vertical), orbit,
          "white support classification")
    check(len(orbit), 4, "white support orbit size")
    lines, pairs = live_targets(white, transverse, vertical)
    families = black_families(white, lines, pairs)
    counts = intersection_counts(families)
    expected = {"A": 697, "B": 7894, "C": 6850, "AB": 0,
                "AC": 0, "BC": 5764, "ABC": 0}
    check(counts, expected, "black family intersections")
    union = sum((-1) ** (len(label) - 1) * count
                for label, count in counts.items())
    check(union, (families[0] | families[1] | families[2]).bit_count(),
          "inclusion-exclusion")
    check(union, 9677, "positions per white support")
    total = len(orbit) * union
    check(total, 38708, "total positions")

    print(f"White supports: {sorted(orbit)}")
    print(f"Representative: {white}; vertical pairs A, B, C: {pairs}")
    print("Intersections:", ", ".join(f"{key}={value}"
                                     for key, value in counts.items()))
    print(f"{union} positions per white support; {total} distinct positions")


if __name__ == "__main__":
    main()
