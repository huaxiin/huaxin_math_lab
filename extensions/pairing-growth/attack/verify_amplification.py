"""Exclude all equal-count pairings at t=17,...,21 on T_36 by an adaptive two-ended row sweep.

Run with Python 3.10 or newer; no external dependencies.
"""

from functools import lru_cache


H = 36
T = 21
NEG = -1000  # No eligible stopping prefix. At most 11 ranks of at most 3 can be added.

TRANSVERSE = [
    {4 * (y + step * x) + x for x in range(4)}
    for y in range(H) for step in (-1, 0, 1) if 0 <= y + 3 * step < H
]
INCIDENT = [
    sum(1 << j for j, g in enumerate(TRANSVERSE) if cell in g) for cell in range(4 * H)
]
ALL_STARTS = (1 << (H - 6)) - 1
WHITE_HITS = [
    sum(1 << a for a in range(H - 6) if a <= y <= a + 6) for y in range(H)
]


@lru_cache(None)
def one_column(starts, extra_whites):
    if starts == 0:
        return 0
    first = (starts & -starts).bit_length() - 1
    best = 1 + one_column(starts & ~(63 << first), extra_whites)
    if extra_whites:
        best = min(best, one_column(starts & ~(127 << first), extra_whites - 1))
    return best


@lru_cache(300_000)
def all_columns(starts, extra_whites):
    if len(starts) == 1:
        return one_column(starts[0], extra_whites)
    return min(one_column(starts[0], j) + all_columns(starts[1:], extra_whites - j)
               for j in range(extra_whites + 1))


def verify():
    row_order = list(range(35, 28, -1)) + list(range(29))
    # Constraints in the middle use only its height, number of whites,
    # and the number b of Maker stones in its first unclosed row.
    budgets = {}
    outer_mask = {}
    for k in range(T + 1):
        n = H - k
        assert n >= 7
        closed = set(row_order[:k])
        outer_mask[k] = sum(1 << i for i, g in enumerate(TRANSVERSE)
                            if all(cell // 4 in closed for cell in g))
        middle_starts = ((1 << (n - 6)) - 1,) * 4
        rows = []
        # A balanced tile must pay 22 white moves.  The one tile in which
        # White has just taken the lead must pay 21 white moves.
        for deficit in (0, 1):
            for t in range(17, T + 1 - deficit):
                black_count = t - deficit
                for b in reversed(range(3)):
                    if black_count > 3*k+b:
                        continue
                    for a in range(t-k+1):
                        s = t - k - a
                        q = all_columns(middle_starts, s)
                        vac = 3*k-black_count+b-a
                        if vac < 0 or 2*(3*n-6-3*s+q) > 4*n-s-b:
                            continue
                        rows.append((b + T - black_count, t, a, q, vac))
        if rows:
            budgets[k] = sorted(rows, reverse=True)
    depth = max(budgets)
    assert set(budgets) == set(range(5, 13))
    eligible_counts = [0] * (depth + 1)
    children = []
    def value(k, hit_transverse, remaining):
        outcome = NEG
        if k in budgets:
            transverse = len(TRANSVERSE) - hit_transverse.bit_count()
            live_closed = (outer_mask[k] & ~hit_transverse).bit_count()
            vertical = sum(mask.bit_count() for mask in remaining)
            coarse = transverse-3*(T-k) + (max(0,vertical-7*(T-k))+5)//6
            choices = budgets[k] if coarse<=2*H-T else ()
            for score, t, a, middle_pairs, vacant_closed in choices:
                extra = t-k
                max_pairs = 2*H-t - (transverse - 3*extra + a)
                if (2*(live_closed-2*a) > vacant_closed or
                    middle_pairs > max_pairs or vertical-7*extra > 6*max_pairs):
                    continue
                if all_columns(tuple(sorted(remaining)), extra) <= max_pairs:
                    outcome = score
                    eligible_counts[k] += 1
                    break
        if k == depth:
            return outcome
        row = row_order[k]
        scores = []
        for col in range(4):
            after = list(remaining)
            after[col] &= ~WHITE_HITS[row]
            scores.append(value(k + 1, hit_transverse | INCIDENT[4 * row + col], after))
        if k == 0:
            children.extend(scores)
        return max(outcome, max(i + score for i, score in enumerate(sorted(scores, reverse=True))))
    root = value(0, 0, [ALL_STARTS] * 4)
    print("allowed lengths:", sorted(budgets))
    print("words passing necessary conditions:", eligible_counts[5:])
    print("root children and root:", children, root)
    if eligible_counts[5:] != [2, 3074, 11372, 38416, 98754, 87016, 48918, 15986]:
        raise ValueError("candidate count mismatch")
    if children != [18, 17, 17, 18] or root != 20:
        raise ValueError("root mismatch")
    print("Balanced paired tiles have at least 22 whites; a tile with one extra white has at least 21.")
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify()
