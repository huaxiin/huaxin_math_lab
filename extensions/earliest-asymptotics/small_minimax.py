"""Exact earliest and guaranteed pairing times on small ordinary n-in-a-row boards."""

from functools import cache
from itertools import combinations
from math import inf


def line_targets(width, height, n):
    result = set()
    for r in range(height):
        for c in range(width):
            for dc, dr in ((1, 0), (0, 1), (1, 1), (-1, 1)):
                if 0 <= c + (n - 1) * dc < width and r + (n - 1) * dr < height:
                    result.add(sum(1 << ((r + j * dr) * width + c + j * dc)
                                   for j in range(n)))
    return tuple(sorted(result))


def solve(size, goals):
    full = (1 << size) - 1

    def cells(mask):
        while mask:
            cell = mask & -mask
            yield cell
            mask ^= cell

    @cache
    def cover(lines):
        if not lines:
            return True
        first = min(lines, key=int.bit_count)
        for a, b in combinations(cells(first), 2):
            pair = a | b
            rest = tuple(sorted({line & ~pair for line in lines if line & pair != pair}))
            if cover(rest):
                return True
        return False

    @cache
    def value(black, white, adversarial):
        free = full ^ (black | white)
        live = [g for g in goals if not g & white]
        if cover(tuple(sorted({g & free for g in live}))):
            return 0
        choices = []
        for b in cells(free):
            if any(g & ~(black | b) == 0 for g in live):
                choice = inf
            else:
                choice = 1 + min((value(black | b, white | w, adversarial)
                                  for w in cells(free ^ b)), default=inf)
            choices.append(choice)
            if adversarial and choice == inf:
                break
            if not adversarial and choice == 1:
                break
        return (max if adversarial else min)(choices, default=inf)

    result = value(0, 0, False), value(0, 0, True)
    value.cache_clear()
    cover.cache_clear()
    return result


if __name__ == "__main__":
    cases = {(2, 2, 2): (inf, inf), (3, 2, 3): (0, 0), (3, 3, 3): (2, inf),
             (4, 3, 3): (2, inf), (4, 3, 4): (0, 0), (4, 4, 4): (1, 1)}
    for (width, height, n), expected in cases.items():
        actual = solve(width * height, line_targets(width, height, n))
        if actual != expected:
            raise ValueError(f"{width} x {height}, n={n}: expected {expected}, got {actual}")
        print(width, height, n, actual, flush=True)
