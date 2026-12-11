"""Exact initial partition and position polynomials on the ordinary tiles.

The coefficients of Z_h(u,v) count distinct pairs (White set, matching);
each matching edge must belong to a live target. The coefficients of Q_h(x,y)
count distinct pairable positions with black and white activities x and y.
Cell (column, row) has number 4*row + column. Python 3.10+, standard library.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb

from verify import targets


def require_equal(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: {actual} != {expected}")


def bitmask(cells):
    return sum(1 << cell for cell in cells)


def local_matchings(line):
    """Nonempty matchings on four vertices, counted by their endpoint mask."""
    cells = [v for v in range(line.bit_length()) if line & (1 << v)]
    options = Counter(bitmask(pair) for pair in combinations(cells, 2))
    options[line] = 3  # The three perfect matchings share this endpoint mask.
    return options


def matched_endpoints(live):
    """Combine one nonempty local matching for each live line."""
    profiles = Counter({0: 1})
    for line in live:
        new = Counter()
        for added, mult in local_matchings(line).items():
            for used, count in profiles.items():
                if not used & added:
                    new[used | added] += mult * count
        profiles = new
    return profiles


def possible_black_counts(live, union, profiles):
    """Deduplicate subsets of the vacancies of all minimal matchings."""
    choices = set()
    for used in profiles:
        if used.bit_count() != 2 * len(live):
            continue
        free = union ^ used
        subset = free
        while subset:
            choices.add(subset)
            subset = (subset - 1) & free
        choices.add(0)
    return Counter(b.bit_count() for b in choices)


def hall_black_counts(live, union):
    """Count black choices independently by the double Hall inequalities."""
    cells = [i for i in range(union.bit_length()) if union & (1 << i)]
    slack = len(cells) - 2 * len(live)
    bounds = {}
    for k in range(1, len(live) + 1):
        for selected in combinations(live, k):
            neighbors = 0
            for line in selected:
                neighbors |= line
            limit = neighbors.bit_count() - 2 * k
            if limit < slack:
                bounds[neighbors] = min(limit, bounds.get(neighbors, slack))
    counts = Counter()
    for k in range(slack + 1):
        for black in combinations(cells, k):
            used = bitmask(black)
            if all((used & neighbors).bit_count() <= limit for neighbors, limit in bounds.items()):
                counts[k] += 1
    return counts


def tile_polynomials(h):
    """Group white sets by their live lines, before summing black positions."""
    n = 4 * h
    lines = tuple(bitmask(t) for t in targets(h))
    if any(t.bit_count() != 4 for t in lines):
        raise ValueError("this enumeration requires four-cell lines")
    if any((a & b).bit_count() > 1 for a, b in combinations(lines, 2)):
        raise ValueError("this enumeration requires pairwise linear targets")
    white_sets = defaultdict(Counter)
    for w in range(1 << n):
        live = tuple(line for line in lines if not line & w)
        white_sets[live][w.bit_count()] += 1

    partition = Counter()
    positions = Counter()
    for live, white_counts in white_sets.items():
        union = 0
        for line in live:
            union |= line
        profiles = matched_endpoints(live)
        dimer_counts = Counter()
        for used, count in profiles.items():
            dimer_counts[used.bit_count() // 2] += count
        black_counts = possible_black_counts(live, union, profiles)
        require_equal(black_counts, hall_black_counts(live, union), "Hall count of black sets")
        for w, multiplicity in white_counts.items():
            outside = n - union.bit_count() - w
            for m, count in dimer_counts.items():
                partition[w, m] += multiplicity * count
            for inside, count in black_counts.items():
                for extra in range(outside + 1):
                    positions[inside + extra, w] += multiplicity * count * comb(outside, extra)
    return partition, positions


def row_product(poly, h):
    result = Counter({(0, 0): 1})
    for _ in range(h):
        product = Counter()
        for (i, j), a in result.items():
            for (k, l), b in poly.items():
                product[i + k, j + l] += a * b
        result = product
    return result


def independent_empty_partition(h):
    """Vertex deletion with an uncovered-line mask, independent of local products."""
    n = 4 * h
    lines = [set(t) for t in targets(h)]
    edges = [[] for _ in range(n)]
    for a, b in combinations(range(n), 2):
        cover = sum(1 << i for i, line in enumerate(lines) if a in line and b in line)
        if cover:
            edges[a].append((b, cover))

    @cache
    def visit(available, missing):
        if not available:
            return {0: 1} if not missing else {}
        if available.bit_count() < 2 * missing.bit_count():
            return {}  # Pairwise linear targets; each dimer serves at most one.
        first_bit = available & -available
        a = first_bit.bit_length() - 1
        rest = available ^ first_bit
        result = Counter(visit(rest, missing))
        for b, cover in edges[a]:
            if rest & (1 << b):
                for m, c in visit(rest ^ (1 << b), missing & ~cover).items():
                    result[m + 1] += c
        return result

    return visit((1 << n) - 1, (1 << len(lines)) - 1)


def main():
    row_z = Counter({(0, 1): 6, (0, 2): 3})
    for w in range(1, 5):
        row_z[w, 0] = comb(4, w)
    row_q = Counter({(b, w): comb(4, w) * comb(4-w, b)
                     for w in range(5) for b in range(5-w) if w or b <= 2})
    for h in range(1, 5):
        z, q = tile_polynomials(h)
        if h <= 3:
            require_equal(z, row_product(row_z, h), "independent rows Z")
            require_equal(q, row_product(row_q, h), "independent rows Q")
        empty = {m: c for (w, m), c in z.items() if w == 0}
        require_equal(empty, independent_empty_partition(h), "empty-board vertex deletion")
        balanced = [q[t, t] for t in range(2*h+1)]
        print(f"h={h}, N_{{h,t}} by increasing t: {balanced}")
        print(f"h={h}, Z_h(0,v) coefficients: {sorted(empty.items())}")
        if h == 4:
            print("Z_4(u,v) by increasing dimer count; row m lists [u^w v^m] for increasing w")
            for m in range(2*h+1):
                print(m, [z[w, m] for w in range(4*h-2*m+1)])
            print("Z_4(1,1) =", sum(z.values()))
            require_equal(sum(z.values()), 604768, "interacting partition")
            require_equal(balanced, [1, 240, 10920, 154880, 793818, 1556640,
                                     1163560, 277536, 9979], "interacting positions")
            print("Z_4(1,v):", [sum(c for (w, k), c in z.items() if k == m)
                                 for m in range(2*h+1)])
    for h, expected in [(5, {9: 1854, 10: 156}), (6, {12: 109})]:
        profiles = matched_endpoints(tuple(bitmask(t) for t in targets(h)))
        empty = Counter()
        for used, count in profiles.items():
            empty[used.bit_count() // 2] += count
        require_equal(empty, independent_empty_partition(h), "empty-board vertex deletion")
        require_equal(empty, expected, "interacting empty-board partition")
        print(f"h={h}, Z_h(0,v) coefficients: {sorted(empty.items())}")


if __name__ == "__main__":
    main()
