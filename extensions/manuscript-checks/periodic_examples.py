"""Check a black-free period, two static upper bounds, a cyclic-cover counterexample and a contract."""
from functools import cache
from itertools import combinations

from excitations import assign
from seam_checks import bits


def witness(height):
    """Return the white cells and the lower ends of the prescribed vertical pairs."""
    if height == 34:
        phases = (0, 17, 26, 9)
        white = {(c, (a + 6 + 7*j) % height) for c, a in enumerate(phases) for j in range(4)}
        starts = {(c, (a - 1) % height) for c, a in enumerate(phases)}
    elif height == 133:
        white = {(0, 4 + 7 * j) for j in range(13)} | {(0, 112)}
        starts = {(0, 88 + 6 * j) for j in range(1, 8) if j != 4}
        for column, phase in enumerate((0, 3, 6), 1):
            white.update((column, phase + 7 * j) for j in range(19))
    elif height == 209:
        white = {(0, row) for row in (3, 10, 181, 205)}
        white.update((0, 23 + 7 * j) for j in range(20))
        starts = {(0, 16)} | {(0, 156 + 6 * j) for j in range(1, 8) if j != 4}
        for column, phase in enumerate((0, 25, 8), 1):
            white.update((column, (phase + 6 + 7 * j) % height) for j in range(29))
            starts.add((column, (phase - 1) % height))
    else:
        raise ValueError(height)
    return white, starts


def check_upper_bound(height, counts, *, balanced=True):
    white, starts = witness(height)
    vertical = [{(c, r), (c, (r + 1) % height)} for c, r in starts]
    occupied = white.copy()
    for pair in vertical:
        assert occupied.isdisjoint(pair)
        occupied.update(pair)
    board = {(c, r) for c in range(4) for r in range(height)}
    assert occupied <= board
    for c, r in board:
        window = {(c, (r + j) % height) for j in range(7)}
        assert white & window or any(pair <= window for pair in vertical)

    transverse = [{(c, (r + slope * c) % height) for c in range(4)}
                  for r in range(height) for slope in (-1, 0, 1)]
    live = [line for line in transverse if white.isdisjoint(line)]
    assert (len(white), len(vertical), len(live)) == counts
    slots = {(i, side): sorted(line - occupied)
             for i, line in enumerate(live) for side in range(2)}
    seats = assign(slots)
    assert seats.keys() == slots.keys()
    for i, line in enumerate(live):
        pair = {seats[i, 0], seats[i, 1]}
        assert len(pair) == 2 and pair <= line and occupied.isdisjoint(pair)
        occupied.update(pair)
    if balanced:
        # Any equally large black set in the unused cells realizes this position.
        assert len(board - occupied) >= len(white)
    else:
        # The free-suffix problem leaves all four spare cells unoccupied.
        assert height == 34 and len(board - occupied) == 4
    print(f'H={height}: {len(white)} whites, {len(vertical)} vertical pairs, '
          f'{len(seats)} transverse endpoints verified.')


def moves(goals, free):
    """All free cells outside live goals have the same effect and cost one move."""
    active = 0
    for goal in goals:
        active |= goal
    yield from bits(active)
    if free > active.bit_count():
        yield 0


def after_black(goals, cell):
    return tuple(sorted({goal & ~cell for goal in goals}))


def after_white(goals, cell):
    return tuple(goal for goal in goals if not goal & cell)


@cache
def paired(goals):
    if not goals:
        return True
    shortest = min(goals, key=int.bit_count)
    for left, right in combinations(bits(shortest), 2):
        pair = left | right
        # A single pair can protect several goals. Its cells then become unavailable.
        remaining = tuple(sorted({goal & ~pair for goal in goals if goal & pair != pair}))
        if paired(remaining):
            return True
    return False


@cache
def defend(goals, free, rounds):
    if paired(goals):
        return True
    if not rounds or free < 2:
        return False
    for black in moves(goals, free):
        residual = after_black(goals, black)
        if 0 in residual:
            return False
        if not any(defend(after_white(residual, white), free - 2, rounds - 1)
                   for white in moves(residual, free - 1)):
            return False
    return True


@cache
def attack(goals, free, turns):
    if not goals or not turns or not free:
        return False
    # Goals requiring too many black stones can never matter at this depth.
    live = tuple(goal for goal in goals if goal.bit_count() <= turns)
    if not live:
        return False
    for black in moves(live, free):
        residual = after_black(live, black)
        if 0 in residual:
            return True
        if free > 1 and all(attack(after_white(residual, white), free - 2, turns - 1)
                            for white in moves(residual, free - 1)):
            return True
    return False


def cover_goals(height):
    def cell(column, row):
        return 1 << (4 * (row % height) + column)

    return tuple(sorted(cell(c, r + 1) | cell(1 - c, r) | cell(2, r)
                        for r in range(height) for c in (0, 1)))


def check_cover():
    base, lift = cover_goals(3), cover_goals(6)
    assert len(set(base)) == 6 and len(set(lift)) == 12
    assert all(goal.bit_count() == 3 for goal in base + lift)
    for goal in base:
        copies = [edge for edge in lift if (edge & 0xfff) | (edge >> 12) == goal]
        assert len(copies) == 2 and not copies[0] & copies[1]
    # Check both the active board and the version with an unused fourth column.
    for columns in (3, 4):
        assert not defend(base, 3 * columns, 1) and defend(base, 3 * columns, 2)
        assert not attack(lift, 6 * columns, 4) and attack(lift, 6 * columns, 5)
    print('Auxiliary cyclic cover: d(3)=2, tau(6)=5 with or without isolated cells.')


def check_contract():
    # Each side has one singleton and the five consecutive triples on a 5-cycle.
    left = [1 << 5] + [sum(1 << ((i + j) % 5) for j in range(3)) for i in range(5)]
    right = [trace << 6 for trace in left]
    goals = tuple(sorted(a | b for a in left for b in right))
    assert len(set(goals)) == 36
    assert not defend(goals, 12, 1) and defend(goals, 12, 2)
    # Verify the particular strategy too. Symmetry lets Black open on the left.
    for black in bits(0x3f):
        residual = after_white(after_black(goals, black), right[0])
        for second in bits(0xfff & ~(black | right[0])):
            # Simulate a move at b_0 when the second attack stays on the left.
            i = second.bit_length() - 7 if second & 0x7c0 else 0
            reply = 1 << (6 + (i - 1) % 5)
            pair = sum(1 << (6 + (i + j) % 5) for j in (1, 2))
            assert not (reply | pair) & (black | second | right[0])
            live = after_white(after_black(residual, second), reply)
            assert all(goal & pair == pair for goal in live)
    print('Twelve-cell contract: d=2 and the prescribed cross-region strategy verified.')


if __name__ == '__main__':
    check_upper_bound(34, (16, 4, 54), balanced=False)
    check_upper_bound(133, (71, 6, 187))
    check_upper_bound(209, (111, 10, 295))
    check_cover()
    check_contract()
