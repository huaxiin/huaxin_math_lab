"""Independent timing and placement checks for the fixed black sweep."""
from itertools import product


def reachable(height):
    """Enumerate all round ends up to and including the end of the sweep."""
    rows = [15 << (4 * i) for i in range(height)]
    board = (1 << (4 * height)) - 1
    positions = {(0, 0)}
    pending = [(0, 0)]
    while pending:
        black, white = pending.pop()
        row = next((mask for mask in rows if not mask & white), None)
        if row is None:
            continue
        options = row & ~black
        if options.bit_count() == 1:
            # Black completes the row before White can reply. At these heights
            # there is no vertical seven and Black never takes column four.
            continue
        next_black = black | (options & -options)
        replies = board & ~(next_black | white)
        while replies:
            reply = replies & -replies
            replies ^= reply
            position = next_black, white | reply
            if position not in positions:
                positions.add(position)
                pending.append(position)
    return positions


def timing_holds(completed, turns):
    """Check the two cumulative conditions on an ordered list of row masks."""
    # First white in each skipped row must arrive before Black passes that row.
    elapsed = 0
    for index, (black, _) in enumerate(completed, start=1):
        elapsed += black.bit_count()
        if elapsed < index:
            return False

    # In an attacked row, the first white arrives exactly at its last black
    # move. Extra whites there and all whites in later attacked rows come later.
    later = 0
    for black, white in reversed(completed):
        if not black:
            continue
        if turns - elapsed < white.bit_count() - 1 + later:
            return False
        later += white.bit_count()
        elapsed -= black.bit_count()
    return True


def predicted_positions(height):
    row_choices = [(2**k - 1, mask << k) for k in range(4) for mask in range(2**(4 - k))]
    positions = set()
    for rows in product(row_choices, repeat=height):
        completed = next((i for i, (_, white) in enumerate(rows) if not white), height)
        if any(black for black, _ in rows[completed + 1:]):
            continue
        black = sum(mask << (4 * i) for i, (mask, _) in enumerate(rows))
        white = sum(mask << (4 * i) for i, (_, mask) in enumerate(rows))
        turns = black.bit_count()
        if white.bit_count() == turns and timing_holds(rows[:completed], turns):
            positions.add((black, white))
    return positions


def verify_placement(height, replies, pairs):
    """Replay fixed white moves. Coordinates here are (row, column), both one-based."""
    black, white, skipped = set(), set(), set()
    for reply in replies:
        row = next(i for i in range(1, height + 1) if i not in skipped)
        column = next(c for c in range(1, 5) if (row, c) not in black)
        black.add((row, column))
        assert 1 <= reply[0] <= height and 1 <= reply[1] <= 4
        assert reply not in black and reply not in white
        white.add(reply)
        skipped.add(reply[0])

    # Every horizontal or diagonal goal meets column four. A final certificate
    # rules out a black win at every earlier time, since stones are never moved.
    assert all((row, 4) in white for row in range(1, height + 1))
    reserved = set()
    for pair in pairs:
        assert len(pair) == 2 and pair.isdisjoint(black | white | reserved)
        assert all(1 <= row <= height and 1 <= col <= 4 for row, col in pair)
        reserved.update(pair)
    for col in range(1, 5):
        for start in range(1, height - 5):
            window = {(row, col) for row in range(start, start + 7)}
            assert white & window or any(pair <= window for pair in pairs)


def verify_schedules():
    for height, expected in enumerate((4, 52, 721, 10590), start=1):
        actual = reachable(height)
        assert len(actual) == expected
        assert actual == predicted_positions(height), height

    # The skipped rows are 2,4,6,8,... Pair them as (2,4), (6,8), ... .
    # Ten rows include all four possible starting phases of a seven-window.
    for height in range(1, 11):
        replies = []
        for row in range(1, height + 1, 2):
            if row < height:
                replies.append((row + 1, 4))
            replies.append((row, 4))
        assert len(replies) == height
        pairs = [{(row, col), (row + 2, col)}
                 for row in range(2, height - 1, 4) for col in (1, 2)]
        pairs += [{(row, 3), (row + 1, 3)} for row in range(1, height, 2)]
        verify_placement(height, replies, pairs)

    # Two six-row blocks include all six phases and send twelve white replies
    # into a three-row suffix. The order inside the suffix is arbitrary.
    suffix = iter(product(range(13, 16), range(1, 5)))
    replies, pairs = [], []
    for start in (1, 7):
        replies.extend([(start + 4, 4), (start + 5, 4), (start, 4)])
        for row in range(start + 1, start + 4):
            replies.extend([next(suffix), next(suffix), (row, 4)])
        pairs.extend({(start + 4, col), (start + 5, col)} for col in range(1, 4))
    verify_placement(15, replies, pairs)
