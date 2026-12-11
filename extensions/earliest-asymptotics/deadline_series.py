"""Verify finite coefficients and infinite arithmetic sections of the deadline series."""

import json
from pathlib import Path
from verify import ceil_div, finite_lower_bound, lift_pair, require, verify_finite, verify_period

ROOT = Path(__file__).resolve().parent
EXPECTED_LAYERS = [
    (0, 6), None, (7, 8), (9, 11), (12, 12), (13, 13),
    (14, 16), (17, 18), (19, 19), (20, 21), (22, 24), (25, 25),
    (26, 27), (28, 29), (30, 31), (32, 33), (34, 34), (35, 37),
]
PERIODIC_CUTS = [(12, 7, 4, 20), (27, 59, 12, 42), (50, 45, 24, 76)]


def cut_counts(record, height, start):
    period = record["height"]
    lo, hi = start, start + height

    def copies(row, span):
        return max(0, ceil_div(hi - span - row, period) - ceil_div(lo - row, period))

    whites = sum(copies(p // 4, 0) for p in record["white"])
    dimers = 0
    for edge in record["pairs"]:
        a, b = lift_pair(edge, period)
        dimers += copies(a // 4, b // 4 - a // 4)
    return whites, dimers


def main():
    data = json.loads((ROOT / "witnesses.json").read_text())
    extra = json.loads((ROOT / "further_heights.json").read_text())
    exact = {h: finite_lower_bound(h) for h in range(17)}
    for record in [*data["finite"], *extra]:
        height, rounds, _ = verify_finite(record)
        require(height not in exact, "duplicate finite witness")
        exact[height] = rounds
    for k, interval in enumerate(EXPECTED_LAYERS):
        # No height above this bound can contribute to the coefficient of y^k.
        upper = (19 * k + 60) // 10
        found = [h for h in range(upper + 1) if exact[h] == k]
        expected = [] if interval is None else list(range(interval[0], interval[1] + 1))
        require(found == expected, f"incorrect layer {k}")
        print(f"[y^{k}]F: heights {found}")
    periodic = data["periodic"]
    verify_period(periodic)
    for h, start, w, m in PERIODIC_CUTS:
        require(cut_counts(periodic, h, start) == (w, m), "cut multiplicities")
        require(cut_counts(periodic, h + 76, start) == (w + 40, m + 112), "period increment")
        require(w + m <= 2 * h, "insufficient black capacity")
        require(w == ceil_div(10 * h - 60, 19), "lower bound not attained")
        print(f"e({h}+76n)={w}+40n, start={start}, dimers={m}+112n")
    print(f"Checked {len(extra)} further finite witnesses and {len(EXPECTED_LAYERS)} complete layers.")


if __name__ == "__main__":
    main()
