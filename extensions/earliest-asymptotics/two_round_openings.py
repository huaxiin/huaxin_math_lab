"""Round-two position and response counts on the ordinary four-by-seven tile."""

from collections import Counter
from itertools import combinations


CELLS = range(28)


def targets():
    lines = [tuple(4 * row + c for c in range(4)) for row in range(7)]
    for low in range(4):
        lines.append(tuple(4 * (low + c) + c for c in range(4)))
        lines.append(tuple(4 * (low + 3 - c) + c for c in range(4)))
    lines.extend(tuple(4 * row + c for row in range(7)) for c in range(4))
    return lines


def mask(cells):
    return sum(1 << cell for cell in cells)


def hall_constraints(lines):
    """For every subfamily, keep the restrictions a black doubleton can violate."""
    unions = [(0, 0)]
    for line in lines:
        edge = mask(line)
        unions.extend([(u | edge, demand + 2) for u, demand in unions])
    excluded = 0
    forbidden_doubletons = set()
    for union, demand in unions:
        slack = union.bit_count() - demand
        if slack < 0:
            return None
        if slack == 0:
            excluded |= union
        if slack == 1:
            forbidden_doubletons.add(union)
    return excluded, forbidden_doubletons


def saturates(lines, black):
    """Independent two-slot matching test for one candidate black doubleton."""
    slots = []
    for line in lines:
        choices = tuple(v for v in line if v not in black)
        slots.extend([choices, choices])
    slots.sort(key=len)
    owner = {}

    def assign(i, seen):
        for v in slots[i]:
            if v not in seen:
                seen.add(v)
                if v not in owner or assign(owner[v], seen):
                    owner[v] = i
                    return True
        return False

    return all(assign(i, set()) for i in range(len(slots)))


def main():
    goals = targets()
    if any(len(set(a) & set(b)) > 1 for a, b in combinations(goals, 2)):
        raise ValueError("The double-slot test needs pairwise linear targets.")
    # Each history is indexed by its two black moves and the first white reply.
    # Distinct positive second replies can be counted without enumerating tables.
    last_replies = Counter()
    count = 0
    for white in combinations(CELLS, 2):
        lines = [g for g in goals if set(white).isdisjoint(g)]
        if 2 * len(lines) > 24:
            continue
        restrictions = hall_constraints(lines)
        remaining = [v for v in CELLS if v not in white]
        for black in combinations(remaining, 2):
            bmask = mask(black)
            usable = (restrictions is not None
                      and not bmask & restrictions[0]
                      and all(bmask & u != bmask for u in restrictions[1]))
            if usable != saturates(lines, black):
                raise ValueError(f"Hall/matching disagreement at {black}, {white}")
            if usable:
                count += 1
                for b1, b2 in (black, black[::-1]):
                    for w1 in white:
                        last_replies[b1, w1, b2] += 1

    first_counts = []
    for b1 in CELLS:
        good = 0
        for w1 in CELLS:
            if w1 != b1 and all(last_replies[b1, w1, b2] > 0
                                for b2 in CELLS if b2 not in (b1, w1)):
                good += 1
        first_counts.append(good)
    expected = [20, 22, 22, 20] + [19] * 20 + [20, 22, 22, 20]
    if count != 23900 or first_counts != expected:
        raise ValueError(f"Unexpected position or response counts: {count}, {first_counts}")
    print(f"N(7,2) = {count}; {sum(first_counts)} certified first-round positions.")
    print("Numbers of winning first replies:", dict(sorted(Counter(first_counts).items())))


if __name__ == "__main__":
    main()
