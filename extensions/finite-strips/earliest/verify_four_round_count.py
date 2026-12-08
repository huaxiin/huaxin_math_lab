"""Check the counting obstruction on every possible four-White set at height 13."""
from itertools import combinations
from math import comb


def main():
    transverse = [
        {4*(y+s*x)+x for x in range(4)}
        for y in range(13) for s in (0, 1, -1) if 0 <= y+3*s < 13
    ]
    vertical = [{4*(y+i)+x for i in range(7)} for x in range(4) for y in range(7)]
    goals = transverse + vertical
    hit = [sum(1 << j for j,g in enumerate(goals) if v in g) for v in range(52)]
    horizontal_or_diagonal = (1 << len(transverse))-1
    columns = [127 << (len(transverse)+7*x) for x in range(4)]
    maximum, maximizers, tested = -1, 0, 0
    for a,b,c,d in combinations(range(52), 4):
        seen = hit[a] | hit[b] | hit[c] | hit[d]
        # In each column select a still-live window whenever possible.
        total = (seen & horizontal_or_diagonal).bit_count() + sum(seen & m == m for m in columns)
        if total > maximum:
            maximum, maximizers = total, 0
        if total == maximum:
            maximizers += 1
        tested += 1
    if (tested, maximum, maximizers) != (comb(52,4), 14, 768):
        raise ValueError((tested, maximum, maximizers))
    print(f"{tested} four-White sets; best guaranteed hit count {maximum}, "
          f"attained by {maximizers} sets. Four rounds would require 15 hits.")


if __name__ == "__main__":
    main()
