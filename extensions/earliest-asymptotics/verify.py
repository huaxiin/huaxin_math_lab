"""Check certificates for earliest attainable pairings on ordinary four-column tiles.

Run with Python 3.10 or later. Cell (column, row) has number 4*row + column.
All input is explicit. The checks use only Python's standard library.
"""

import json
from itertools import combinations
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def targets(height):
    """Targets indexed by their minimum row on a board with open ends."""
    for row in range(height):
        yield tuple(4 * row + c for c in range(4))
        if row + 3 < height:
            yield tuple(4 * (row + c) + c for c in range(4))
            yield tuple(4 * (row + 3 - c) + c for c in range(4))
        if row + 6 < height:
            for c in range(4):
                yield tuple(4 * (row + j) + c for j in range(7))


def read_position(record):
    height = record["height"]
    white = set(record["white"])
    pairs = [tuple(pair) for pair in record["pairs"]]
    used = set(white)
    require(len(white) == len(record["white"]), "duplicate white stone")
    for pair in pairs:
        require(len(pair) == 2 and pair[0] != pair[1], f"invalid pair {pair}")
        require(used.isdisjoint(pair), f"occupied endpoint in pair {pair}")
        used.update(pair)
    require(all(0 <= p < 4 * height for p in used), "cell outside the board")
    return height, white, pairs


def check_coverage(white, pairs, goals):
    edges = {tuple(sorted(pair)) for pair in pairs}
    count = 0
    for goal in goals:
        if white.isdisjoint(goal):
            require(any(pair in edges for pair in combinations(sorted(goal), 2)),
                    f"unprotected target {goal}")
        count += 1
    return count


def ceil_div(n, d):
    return -(-n // d)


def finite_lower_bound(height):
    """Construct the intersecting seven-cell windows from the counting proof."""
    bound = max(0, ceil_div(10 * height - 60, 19))
    goals = list(targets(height))
    for k in range(1, (height - 1) // 6 + 1):
        overlaps = max(0, 7 * k - height)
        starts = [7 * i - min(i, overlaps) for i in range(k)]
        shared_rows = set(starts[1:overlaps + 1])
        selected = []
        for goal in goals:
            rows = {p // 4 for p in goal}
            if len(rows) == 7 and min(rows) not in starts:
                continue
            if len(rows) == 1 and rows & shared_rows:
                continue
            selected.append(goal)
        expected = 3 * height - 6 + 4 * k - overlaps
        require(len(selected) == expected, "incorrect size of counting family")
        loads = [0] * (4 * height)
        seen_pairs = set()
        for goal in selected:
            inside = set(combinations(sorted(goal), 2))
            require(seen_pairs.isdisjoint(inside), "two selected lines share a pair")
            seen_pairs.update(inside)
            for point in goal:
                loads[point] += 1
        require(max(loads) <= 4, "white point lies on more than four selected lines")
        bound = max(bound, ceil_div(expected - 2 * height, 3))
    return bound


def verify_finite(record):
    height, white, pairs = read_position(record)
    rounds = len(white)
    require(rounds + len(pairs) <= 2 * height, "insufficient room for Black")
    count = check_coverage(white, pairs, targets(height))
    lower = finite_lower_bound(height)
    require(lower == rounds, f"height {height}: lower {lower}, witness {rounds}")
    return height, rounds, count


def lift_pair(pair, period):
    """Lift a pair to its short displacement, with its first row in [0, period)."""
    a, b = pair
    span = (b // 4 - a // 4) % period
    if span > period // 2:
        a, b = b, a
        span = period - span
    require(span <= 6, f"pair {pair} cannot fit into any local target")
    return a, 4 * (a // 4 + span) + b % 4


def verify_period(record):
    period, white, pairs = read_position(record)
    require((period, len(white), len(pairs)) == (76, 40, 112), "unexpected period counts")
    phases = (0, 17, 68, 9)
    white_formula = {4 * ((phase + 6 + 7 * j) % period) + col
                     for col, phase in enumerate(phases) for j in range(10)}
    require(white == white_formula, "white phases differ from the construction")
    vertical = {(4 * ((phase - 1) % period) + col, 4 * phase + col)
                for col, phase in enumerate(phases)}
    vertical = {tuple(sorted(pair)) for pair in vertical}
    require(vertical == {tuple(sorted(p)) for p in pairs if p[0] % 4 == p[1] % 4},
            "vertical dimers differ from the construction")

    # Verify targets in the ordinary infinite lift, including the seam at row 76.
    lifted = [lift_pair(pair, period) for pair in pairs]
    delta = 4 * period
    white_strip = {point + k * delta for point in white for k in range(3)}
    pairs_strip = [(a + k * delta, b + k * delta) for a, b in lifted for k in range(3)]
    goals = (g for g in targets(period + 6) if min(g) // 4 < period)
    count = check_coverage(white_strip, pairs_strip, goals)
    require(count == 532, "incorrect number of periodic targets")

    # At height h >= 6, extending by 76 rows adds 40 whites and 112 complete
    # dimers at each phase. Heights 6..81 represent every residue class.
    for height in range(1, period + 6):
        for start in range(period):
            lo, hi = 4 * start, 4 * (start + height)
            w = sum(lo <= point < hi for point in white_strip)
            m = sum(lo <= a < hi and lo <= b < hi for a, b in pairs_strip)
            if w + m <= 2 * height and 19 * w <= 10 * height:
                break
        else:
            raise ValueError(f"no balanced cut meeting the upper bound at height {height}")

    # Exact-height witnesses for the cuts listed in the December 11 manuscript.
    exact_cuts = (
        (41, 45, 20, 60),
        (43, 45, 21, 64),
        (53, 42, 26, 80),
        (56, 38, 28, 83),
        (57, 38, 28, 85),
        (64, 31, 32, 94),
    )
    for height, start, rounds, dimers in exact_cuts:
        lo, hi = 4 * start, 4 * (start + height)
        white_cut = sorted(point - lo for point in white_strip if lo <= point < hi)
        pair_cut = [(a - lo, b - lo) for a, b in pairs_strip if lo <= a < hi and lo <= b < hi]
        require((len(white_cut), len(pair_cut)) == (rounds, dimers),
                f"wrong counts in the height-{height} periodic cut")
        _, _, target_count = verify_finite(
            {"height": height, "white": white_cut, "pairs": pair_cut},
        )
        print(f"e({height}) = {rounds}: phase {start}, {dimers} pairs, {target_count} targets checked.")
    return count


def main():
    records = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    count = verify_period(records["periodic"])
    print(f"Period 76: 40 white stones, 112 pairs, {count} targets; cuts 1..81 passed.")
    known = [2, 2, 3, 3, 3, 4, 5, 6, 6, 6]
    require([finite_lower_bound(h) for h in range(7, 17)] == known,
            "finite counting bound disagrees with the reference values at heights 7..16")
    require([r["height"] for r in records["finite"]] == list(range(17, 37)),
            "expected one certificate for every height from 17 through 36")
    for record in records["finite"]:
        height, rounds, count = verify_finite(record)
        print(f"e({height}) = {rounds}: matching lower bound and all {count} targets checked.")


if __name__ == "__main__":
    main()
