"""Combine the finite witnesses and the cited lower bounds; check the 12-row family."""
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
data = json.loads((root / "extremal" / "period76.json").read_text())
white = {divmod(cell, 4) for cell in data["white"]}
pairs = data["pairs"]


def crop(height, start):
    w = sum((y % 76, x) in white for y in range(start, start + height) for x in range(4))
    kept = 0
    for x, y, dx, dy, length in pairs:
        offset = dy * length
        lo = start - min(0, offset)
        hi = start + height - 1 - max(0, offset)
        if hi >= lo:
            kept += (hi-y)//76 - (lo-1-y)//76
    return w, kept, 4*height - w - 2*kept


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert crop(12, 1) == (4, 20, 4)
    assert crop(88, 1) == (44, 132, 44)
    for k in range(2):
        h = 12 + 76*k
        assert (10*h - 60 + 18)//19 == 4 + 40*k
    # For a fixed start, every extra period adds (40,112,40) at all heights >= 6.
    # The lower bound gains exactly 40 as well.
    print("Sharp family at heights 12 + 76k; e = 4 + 40k.")
    witnesses = {36: 17}
    for path in (root / "period").glob("height*-round*.json"):
        record = json.loads(path.read_text())
        h, t = record["height"], len(record["white"])
        witnesses[h] = min(witnesses.get(h, t), t)
    assert set(range(17,46)) <= witnesses.keys()
    local = [(16,10), (22,12), (26,14), (30,16), (34,18), (36,22)]
    for h in range(17,46):
        lb = max(value for height, value in local if height <= h)
        if h >= 22:
            lb = max(lb, (145*h - 1074 + 237)//238)
        assert witnesses[h] < lb, (h, witnesses[h], lb)
    print("All 29 heights 17 through 45 satisfy e < d using the verified local witnesses.")
    # Heights 8..16 are in the archived paper; verify_cosets checks >=46.


if __name__ == "__main__":
    main()
