"""Check the ordinary height-13 lower bound and the auxiliary cap results."""
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
# Row reflection fixes Black's first stone at (1,6).
REPRESENTATIVES = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15,
                   16, 17, 18, 20, 21, 22, 23, 24)


def run(*args):
    subprocess.run(args, check=True)


def main():
    with TemporaryDirectory() as temp:
        suffix = ".exe" if os.name == "nt" else ""
        exact = Path(temp) / ("exact" + suffix)
        count = Path(temp) / ("count" + suffix)
        for source, exe in [("verify_lower13.cpp", exact), ("verify_lower13_count.cpp", count)]:
            run("g++", "-std=c++17", "-O3", HERE / source, "-o", exe)
            run(exe)
        # Restart the transposition table between batches to limit peak memory.
        for start in range(0, len(REPRESENTATIVES), 4):
            run(exact, *map(str, REPRESENTATIVES[start:start + 4]))

    def reflected(cell):
        y, x = divmod(cell, 4)
        return 4 * (12 - y) + x

    excluded = set(REPRESENTATIVES) | {reflected(v) for v in REPRESENTATIVES}
    remaining = set(range(52)) - {25} - excluded
    if len(excluded) != 45 or remaining != {13, 19, 26, 27, 35, 37}:
        raise ValueError("Unexpected opening classes")
    print("45 of 51 first White moves refuted at cutoff 7.", flush=True)
    run(sys.executable, "-B", HERE / "verify_cap_lower.py")
    run(sys.executable, "-B", HERE / "verify_degree_rule.py")


if __name__ == "__main__":
    main()
