"""Exhaust all period-two sweeps for the scalar penalty 36*g + 24*m.

The inputs are unordered pairs of row-rank permutations: exchanging parity
amounts to shifting an infinite cyclic test word by one row.
"""

from itertools import combinations_with_replacement, permutations, product
from verify_sweep import RANK, check


def statistics(word):
    n = len(word)
    penalty = 0
    uses = [0] * 8
    for i, x in enumerate(word):
        repeated = sum(any(word[(i-d) % n] == x + s*d for d in (1,2,3))
                       for s in (-1,1))
        missing = 4-len({word[(i-d) % n] for d in range(7)})
        uses[4*(i%2)+x] += 1
        penalty += 108 + 144*repeated + 24*missing
    return penalty, uses


def verify_optimum():
    orders = list(permutations(range(4)))
    candidates = set(combinations_with_replacement(orders, 2))
    assert len(candidates) == 300
    for n in (2, 4, 6):
        for word in product(range(4), repeat=n):
            penalty, uses = statistics(word)
            reject = set()
            for ranks in candidates:
                flattened = ranks[0] + ranks[1]
                weights = penalty - 72*sum(a*b for a,b in zip(uses,flattened))
                if 3*weights < 44*n:
                    reject.add(ranks)
            candidates.difference_update(reject)
        print("period", n, "surviving sweep pairs:", len(candidates))
    assert candidates == {RANK}
    check(44,3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    verify_optimum()
