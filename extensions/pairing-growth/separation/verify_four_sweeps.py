"""Check four single-ended Maker sweeps that bridge the finite height ranges."""
from functools import lru_cache

NEG = -1000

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


def upper_score(H, T):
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


    max_b = {}
    for k in range(T + 1):
        assert H - k >= 7
        eligible = [b for b in range(3) if T - b <= 3 * k
                    and 22 * T - 10 * H + 60 - 12 * k - 3 * b >= 0]
        if eligible:
            max_b[k] = max(eligible)
    if not max_b:
        return NEG
    depth = max(max_b)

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
                score = max_b[k]
        if k == depth:
            return score
        options = []
        for col in range(4):
            next_starts = list(remaining_starts)
            next_starts[col] &= ~WHITE_HITS[k]
            score_if_col = value(k + 1, hit_transverse | INCIDENT[4 * k + col], next_starts)
            options.append(score_if_col)
        # Give the column with highest future score rank 0, next highest rank 1, etc.
        for rank, future in enumerate(sorted(options, reverse=True)):
            score = max(score, rank + future)
        return score

    return value(0, 0, [ALL_STARTS] * 4)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for height, rounds in [(22,11),(26,13),(30,15),(34,17)]:
        score = upper_score(height, rounds)
        if score >= rounds:
            raise ValueError((height, rounds, score))
        print(f"T_{height}: root upper score {score} < {rounds}, so d >= {rounds + 1}.")
