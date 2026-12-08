"""Replay sharpness witnesses for the specified two-cap strategies on heights 12--15.

The profile verifiers separately check the full strategy trees. This script reads
the actual moves in those trees and checks every global prefix of each witness.
"""
import gzip
import json
from pathlib import Path
import subprocess
import sys

from verify_12_15 import cap, ordinary


HERE = Path(__file__).resolve().parent
# Local numbering is 4*y+x, starting at the outer edge. In each complete game,
# Black plays the entire upper trace before starting the lower trace.
SIX_COMPLETE = [(0, 10), (1, 3), (2, 17), (4, 14), (5, 6), (12, 8),
                (15, 18), (20, 22), (11, 19), (16, 21)]
SIX_COMPLETE_12 = [(9, 13), (19, 14), (7, 6), (3, 11), (15, 18), (22, 12),
                   (16, 21), (1, 2), (20, 23), (0, 5)]
SIX_LATE_12 = [(20, 14), (6, 12), (19, 23), (4, 5)]
SEVEN_COMPLETE = [(0, 15), (1, 3), (2, 16), (4, 14), (5, 6), (12, 22),
                  (20, 25), (24, 26), (8, 18), (13, 17), (9, 10)]
SEVEN_LATE = [(0, 15), (20, 25), (23, 22), (16, 12), (26, 21)]


def cells(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def check_cap_paths(height, paths):
    """Read CAP1's depth-first encoding. Reused positions have no new bytes."""
    n = 4 * height
    goal_masks = [sum(1 << (4*y + x) for x, y in g) for g in cap(height)]
    wanted = {}
    checked = set()
    for number, path in enumerate(paths):
        black = white = 0
        for turn, (b, w) in enumerate(path):
            if all(g & white for g in goal_masks):
                raise ValueError("Move assigned to an already finished cap")
            if not (0 <= b < n and 0 <= w < n and b != w) or (black | white) & ((1 << b) | (1 << w)):
                raise ValueError("Illegal local move")
            wanted.setdefault(black | (white << n), []).append((number, turn))
            black |= 1 << b
            if any(g & black == g for g in goal_masks):
                raise ValueError("Black wins before the recorded reply")
            white |= 1 << w

    with gzip.open(HERE / f"cap{height}_{height-1}_{height+4}.bin.gz", "rb") as f:
        data = f.read()
    if data[:6] != b"CAP1" + bytes((height, height-1)):
        raise ValueError("Wrong cap header")
    goal_count = sum(map(len, paths))
    full = (1 << n) - 1
    cursor = 6
    seen = set()

    def visit(black, white):
        nonlocal cursor
        key = black | (white << n)
        if key in seen or len(checked) == goal_count:
            return
        seen.add(key)
        tag = data[cursor]
        cursor += 1
        queries = wanted.get(key, ())
        if tag != 255:
            pairs = data[cursor:cursor + 2*tag]
            cursor += 2*tag
            if queries:
                partners = dict(zip(pairs[::2], pairs[1::2]))
                partners.update(zip(pairs[1::2], pairs[::2]))
                masks = [(1 << a) | (1 << b) for a, b in zip(pairs[::2], pairs[1::2])]
                live = [g for g in goal_masks if not g & white]
                for mask in masks:
                    if not any(g & mask == mask and sum(g & p == p for p in masks) == 1
                               for g in live):
                        raise ValueError("Witness uses a redundant table pair")
                for number, turn in queries:
                    for j in range(turn, len(paths[number])):
                        b, w = paths[number][j]
                        if partners.get(b) != w:
                            raise ValueError("Leaf move is not its recorded partner")
                        checked.add((number, j))
            return
        free = full & ~(black | white)
        replies = data[cursor:cursor + free.bit_count()]
        cursor += len(replies)
        for number, turn in queries:
            b, w = paths[number][turn]
            index = (free & ((1 << b) - 1)).bit_count()
            if not free & (1 << b) or replies[index] != w:
                raise ValueError("Move differs from the strategy-tree reply")
            checked.add((number, turn))
        for b, w in zip(cells(free), replies):
            visit(black | (1 << b), white | (1 << w))

    visit(0, 0)
    if len(checked) != goal_count:
        raise ValueError("Some local replies were never verified")


def enough_pairs(lines):
    owner = {}

    def augment(slot, seen):
        for cell in lines[slot // 2]:
            if cell in seen:
                continue
            seen.add(cell)
            if cell not in owner or augment(owner[cell], seen):
                owner[cell] = slot
                return True
        return False

    return all(augment(slot, set()) for slot in range(2 * len(lines)))


def check_witness(height, upper, lower, last_round):
    all_lines = ordinary(height)
    # Choose all transverse goals and just the lowest vertical seven in each
    # column. These goals meet pairwise in at most one cell.
    lines = [line for line in all_lines if len(line) == 4 or min(y for _, y in line) == 0]
    if any(len(g & f) > 1 for i, g in enumerate(lines) for f in lines[:i]):
        raise ValueError("The chosen targets might share a pair")
    black, white = set(), set()
    def check_position():
        live = [line - black for line in lines if line.isdisjoint(white)]
        if enough_pairs(live):
            raise ValueError(f"Missing counting obstruction at round {len(white)}")

    check_position()
    for on_top, path in ((True, upper), (False, lower)):
        for b, w in path:
            bp = (b % 4, height-1-b//4 if on_top else b//4)
            wp = (w % 4, height-1-w//4 if on_top else w//4)
            if bp == wp or {bp, wp} & (black | white):
                raise ValueError("Invalid global move")
            black.add(bp)
            if any(line <= black for line in all_lines):
                raise ValueError("Black won")
            white.add(wp)
            check_position()
    if len(white) != last_round:
        raise ValueError("Wrong final round")
    print(f"4 x {height}: no global pairing at rounds 0 through {last_round}.")


def main():
    check_cap_paths(6, [SIX_COMPLETE, SIX_COMPLETE_12, SIX_LATE_12])
    check_cap_paths(7, [SEVEN_COMPLETE, SEVEN_LATE])
    # The identical lower-eight trace and all of its actual tree replies are
    # also used in the sixteen-row witness.
    witness = HERE / "trace22.json"
    subprocess.run([sys.executable, str(HERE / "verify_trace22.py"),
                    str(HERE / "cap8_9_14.txt.gz"), str(witness)], check=True)
    eight_late = json.loads(witness.read_text(encoding="utf-8"))["lower_local"]
    check_witness(12, SIX_COMPLETE_12, SIX_LATE_12, 14)
    check_witness(13, SIX_COMPLETE, SEVEN_LATE, 15)
    check_witness(14, SEVEN_COMPLETE, SEVEN_LATE, 16)
    check_witness(15, SEVEN_COMPLETE, eight_late, 19)


if __name__ == "__main__":
    main()
