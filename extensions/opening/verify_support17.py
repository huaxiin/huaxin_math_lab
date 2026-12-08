"""Check that any winning Black strategy on T27 must realize at least 17 of 23
specified lines across its possible terminal positions, assuming the
one-ended thirteen-column defense for the empty end blocks.
"""
import gzip
from itertools import combinations
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
from geometry import canonical, endblock, ordinary
from verify_support import main as verify_original_pairs


SLOPE = {"H": 0, "D+": 1, "D-": -1}
NAME = {v: k for k, v in SLOPE.items()}


def reflected(lines, flip_x, flip_y):
    result = set()
    for direction, intercept in lines:
        slope = SLOPE[direction]
        if flip_x:
            intercept += 3 * slope
            slope = -slope
        if flip_y:
            intercept = 26 - intercept
            slope = -slope
        result.add((NAME[slope], intercept))
    return frozenset(result)


def projected_family(omitted, m, a, left, right):
    goals = set(ordinary(27))
    dropped = {
        frozenset((x, c + SLOPE[tag] * x) for x in range(4))
        for tag, c in omitted
    }
    if len(goals) != 159 or not dropped <= goals:
        raise ValueError("invalid original targets")
    if not (4 <= a <= 13 and 4 <= 27 - a - m <= 13):
        raise ValueError("end-cap hypothesis not applicable")
    ends = endblock(0, a, True, left) | endblock(a + m, 27 - a - m, False, right)
    middle = {
        frozenset((x, y - a) for x, y in g if a <= y < a + m)
        for g in goals - dropped if not any(s <= g for s in ends)
    }
    if not middle or any(len(e) < 2 for e in middle):
        raise ValueError("missing central defense")
    return canonical(m, middle)


def build(source, dest):
    subprocess.run(["g++", "-O3", "-std=c++17", str(source), "-o", str(dest)],
                   check=True)


def main():
    verify_original_pairs()
    data = json.loads((HERE / "line_pairs.json").read_text())
    edges = {frozenset(map(tuple, pair)) for pair, config in data}
    vertices = sorted(set.union(*(set(e) for e in edges)))
    forbidden = set()
    for s in combinations(vertices, 7):
        s = frozenset(s)
        if not any(e <= s for e in edges):
            forbidden.add(s)
    horizontal = frozenset(("H", c) for c in range(10, 17))
    asymmetric = frozenset({("D+", 8), ("D+", 13), ("D-", 11),
                            ("H", 10), ("H", 14), ("H", 15), ("H", 16)})
    orbit = {reflected(asymmetric, fx, fy) for fx in (False, True)
             for fy in (False, True)}
    if len(orbit) != 4 or forbidden != (orbit | {horizontal}):
        raise ValueError("independent 7-sets did not have the two stated forms")

    with TemporaryDirectory() as temp:
        folder = Path(temp)
        ext = ".exe" if sys.platform == "win32" else ""
        small, large = folder / ("small" + ext), folder / ("large" + ext)
        build(HERE / "clean_audit.cpp", small)
        build(HERE.parent / "period8" / "check_period8.cpp", large)
        four = projected_family(horizontal, 4, 10, 0, 0)
        row = " ".join(map(str, (16, 0, 0, len(four), *four))) + "\n"
        ans = subprocess.run([str(small)], input=row, text=True, capture_output=True,
                             check=True).stdout.split()
        if len(ans) != 2 or ans[0] != "1":
            raise ValueError("horizontal exception-case defense failed")
        seven = projected_family(asymmetric, 7, 9, 0, 0)
        proof = folder / "support.cert"
        with gzip.open(HERE / "support17-seven.cert.gz", "rb") as old, proof.open("wb") as new:
            shutil.copyfileobj(old, new)
        result = subprocess.run([str(large), str(proof)], text=True, capture_output=True,
                                input=" ".join(map(str, seven)), check=True)
        print("Four-row raw minimax:", ans[1], "stored nonterminal positions.")
        print("Seven-row certificate:", result.stdout.strip())
    print("All 5 possibilities for 7 missing lines excluded. Terminal support >= 17 of 23.")


if __name__ == "__main__":
    main()
