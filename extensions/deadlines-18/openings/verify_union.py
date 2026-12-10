"""Replay the opening certificates and count their union on the physical board."""
from pathlib import Path

from h12.verify_asymmetric import main as asymmetric_openings
from standard.verify import main as standard_openings
from verify_guard import replay


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    standard = standard_openings()
    extra_twelve = asymmetric_openings()
    extra_thirteen = replay(13)
    fourteen = replay(14)
    extra_fifteen = replay(15)
    assert standard[12].isdisjoint(extra_twelve)
    assert standard[12] | extra_twelve == set(range(48))
    assert standard[13].isdisjoint(extra_thirteen)
    assert standard[13] | extra_thirteen == set(range(52))
    assert fourteen == set(range(12)) | set(range(44, 56))

    # The complete strategies for these 12 eight-row roots have clocks (8,13)
    # and are replayed by cap8/verify_deadline22.py. The other piece is a
    # standard seven-row cap with clocks (6,11), replayed above.
    archived = Path(__file__).resolve().parents[2] / "finite-strips" / "short_roots.txt"
    roots = [int(line.split()[0]) for line in archived.read_text().splitlines()]
    assert len(set(roots)) == 12 and max(8 + 11, 6 + 13) == 19
    old_fifteen = {4 * yy + xx for b in roots for y, x in [divmod(b, 4)]
                   for yy in (y, 14 - y) for xx in (x, 3 - x)}
    assert len(old_fifteen) == 44 and old_fifteen.isdisjoint(extra_fifteen)
    assert old_fifteen | extra_fifteen == set(range(60)) - {16, 19, 40, 43}
    print("Opening coverage by height: 12: 48/48, 13: 52/52, 14: 24/56, 15: 56/60.")


if __name__ == "__main__":
    main()
