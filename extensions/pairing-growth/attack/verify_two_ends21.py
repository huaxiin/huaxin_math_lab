"""Exclude a pairing at round 21 on T_36 by an adaptive two-ended row sweep.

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
        assert len(set(range(H)) - closed) == n
        outer_mask[k] = sum(1 << i for i, g in enumerate(TRANSVERSE)
                            if all(cell // 4 in closed for cell in g))
        middle_starts = ((1 << (n - 6)) - 1,) * 4
        budget = []
        for b in reversed(range(3)):
            if T > 3 * k + b:
                continue
            for extra_closed in range(T - k + 1):
                middle_whites = T - k - extra_closed
                middle_pairs = all_columns(middle_starts, middle_whites)
                middle_live = 3 * n - 6 - 3 * middle_whites
                middle_vacant = 4 * n - middle_whites - b
                outer_vacant = 3 * k - T + b - extra_closed
                if outer_vacant < 0 or 2 * (middle_live + middle_pairs) > middle_vacant:
                    continue
                budget.append((b, extra_closed, middle_pairs, outer_vacant))
        if budget:
            budgets[k] = budget
    depth = max(budgets)
    assert set(budgets) == set(range(7, 13))
    eligible_counts = [0] * (depth + 1)
    children = []
    def value(k, hit_transverse, remaining):
        outcome = NEG
        if k in budgets:
            extra = T - k
            live_all = len(TRANSVERSE) - hit_transverse.bit_count() - 3 * extra
            vertical_simple = max(0, sum(mask.bit_count() for mask in remaining) - 7 * extra)
            if live_all + (vertical_simple + 5) // 6 <= 2 * H - T:
                live_closed = (outer_mask[k] & ~hit_transverse).bit_count()
                vertical_global = None
                for b, closed_extra, required_middle, vacant_closed in budgets[k]:
                    if 2 * (live_closed - 2 * closed_extra) > vacant_closed:
                        continue
                    available_for_vertical = 2 * H - T - live_all - closed_extra
                    if required_middle > available_for_vertical:
                        continue
                    if vertical_global is None:
                        vertical_global = all_columns(tuple(sorted(remaining)), extra)
                    if vertical_global <= available_for_vertical:
                        outcome = b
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
    print("words passing necessary conditions:", eligible_counts[7:])
    print("root children and root:", children, root)
    if eligible_counts[7:] != [11372, 38416, 98754, 87016, 48918, 15986]:
        raise ValueError("candidate count mismatch")
    if children != [18, 17, 17, 18] or root != 20:
        raise ValueError("root mismatch")
    print("No adaptive deadline through 21 rounds on ordinary T_36; d(36) >= 22.")
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify()
