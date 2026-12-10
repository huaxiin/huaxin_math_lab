"""Exclude a pairing at round 20 on T_36 by an adaptive row sweep.

Run with Python 3.10 or newer; no external dependencies.
"""

from functools import lru_cache


H = 36
T = 20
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
    max_b = {}
    for k in range(T + 1):
        assert H - k >= 7
        eligible = [b for b in range(3) if T - b <= 3 * k
                    and 22 * T - 10 * H + 60 - 12 * k - 3 * b >= 0]
        if eligible:
            max_b[k] = max(eligible)
    assert max_b == {6: 2, 7: 2, 8: 2, 9: 2, 10: 2, 11: 2}
    depth = max(max_b)
    eligible_counts = [0] * (depth + 1)
    child_scores = {}

    def value(k, hit_transverse, remaining_starts):
        score = NEG
        if k in max_b:
            extra = T - k
            transverse_lb = len(TRANSVERSE) - hit_transverse.bit_count() - 3 * extra
            vertical_lb = max(0, sum(v.bit_count() for v in remaining_starts) - 7 * extra)
            pairs_available = 2 * H - T
            if (transverse_lb + (vertical_lb + 5) // 6 <= pairs_available and
                    transverse_lb + all_columns(tuple(sorted(remaining_starts)), extra)
                    <= pairs_available):
                eligible_counts[k] += 1
                score = max_b[k]
        if k == depth:
            return score
        options = []
        for col in range(4):
            next_starts = list(remaining_starts)
            next_starts[col] &= ~WHITE_HITS[k]
            score_if_col = value(k + 1, hit_transverse | INCIDENT[4 * k + col], next_starts)
            options.append(score_if_col)
            if k == 0:
                child_scores[col] = score_if_col
        # Give the column with highest future score rank 0, next highest rank 1, etc.
        for rank, future in enumerate(sorted(options, reverse=True)):
            score = max(score, rank + future)
        return score

    root = value(0, 0, [ALL_STARTS] * 4)
    print("capacity-eligible words by length:", eligible_counts)
    print("root child values:", child_scores)
    print("guaranteed upper bound on b + rank sum:", root)
    if root != 19 or eligible_counts[6:] != [4056, 12650, 16012, 31394, 35580, 20626]:
        raise AssertionError("unexpected certificate result")
    print("A pairing at round 20 would require b + rank sum >= 20. Therefore d(36) >= 21.")


if __name__ == "__main__":
    verify()
