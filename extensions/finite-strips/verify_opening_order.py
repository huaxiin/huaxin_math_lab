"""Check the first-two-move classification against the published eight-row root replies.

Run this after replaying the general (9,14) and selected (8,13) certificate trees.
The argument is a continuation from exactly the same position, with Black to
move first in both simulated games.
"""
import argparse
import gzip
from pathlib import Path


def reflect(i):
    return 4*(i//4) + 3-i%4


def general_replies(archive):
    # All 32 cells occur in the initial eight-row residual target family.
    with gzip.open(archive, "rb") as src:
        last = b""
        for row in src:
            last = row
    node, *entries = last.split()
    if int(node) != 909169 or len(entries) != 32:
        raise ValueError("Unexpected root in the general eight-row strategy")
    return [int(entry.split(b":")[0]) for entry in entries]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", nargs="?", type=Path, default=Path(__file__).resolve().parent,
                        help="folder containing cap8_9_14.txt.gz and short_roots.txt")
    folder = parser.parse_args().folder
    usual = general_replies(folder/"cap8_9_14.txt.gz")
    short = {}
    for line in (folder/"short_roots.txt").read_text(encoding="ascii").splitlines():
        black, white, node = map(int, line.split())
        if black in short or black == white or node <= 0:
            raise ValueError("Malformed selected root")
        short[black] = white
    assert len(short) == 12 and set(short).isdisjoint(map(reflect,short))

    by_first = []
    contacts = 0
    for first in range(32):
        # Select a common horizontal orientation immediately upon the first move.
        oriented_first = first
        if first not in short and (reflect(first) in short or usual[first] != 29):
            oriented_first = reflect(first)
        if oriented_first in short:
            by_first.append(62)
            contacts += 32
            continue

        w = usual[oriented_first]
        assert w == 29
        opposite_contact = len(short)
        contacts += opposite_contact
        same_half = 0
        for second in range(32):
            if second == oriented_first or second == w:
                continue
            # Actual: first, w, second. Simulated: second, w, first.
            # The rest of the already certified shorter strategy is identical.
            if short.get(second) == w:
                same_half += 1
        assert same_half == 10
        by_first.append(same_half + opposite_contact)

    assert by_first.count(62) == 24 and by_first.count(22) == 8
    assert contacts == 864 and 2*sum(by_first) == 3328
    print("Either specified initial half: 864/1024 pairs of first contacts suffice.")
    print("Ordinary 4 x 16 board: 3328 of 3968 ordered first-two Black moves suffice")
    print("for a protective pairing by round 22, with White responding online.")


if __name__ == "__main__":
    main()
