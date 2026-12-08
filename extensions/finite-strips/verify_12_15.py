"""Check the local strategies and pairing deadlines on ordinary four-column tiles of heights 12 to 15.

Run with Python 3.10+ and a C++17 g++. Each strategy is decompressed in a
temporary directory. The root, geometry and both deadlines are checked.
"""
import gzip
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent


def ordinary(height):
    transverse = {
        frozenset((x, y + slope*x) for x in range(4))
        for y in range(height) for slope in (-1, 0, 1)
        if 0 <= y + 3*slope < height
    }
    longitudinal = {
        frozenset((x, y + j) for j in range(7))
        for x in range(4) for y in range(height - 6)
    }
    return transverse | longitudinal


def cap(height):
    # The outer edge is local row 0; increasing local y moves toward the seam.
    segments = [tuple((x, t) for t in range(4)) for x in range(4)]
    segments += [((2, 0), (1, 1), (0, 2)),
                 ((1, 0), (2, 1), (3, 2)), ((1, 0), (0, 1))]
    return ordinary(height) | {
        frozenset((x, height - 1 - t) for x, t in line) for line in segments
    }


def check_join(a, b, first, second, expected_size, bound):
    height = a + b
    pieces = cap(a) | {
        frozenset((x, height - 1 - y) for x, y in line) for line in cap(b)
    }
    goals = ordinary(height)
    if len(goals) != expected_size or not all(any(p <= g for p in pieces) for g in goals):
        raise ValueError(f"Incorrect geometric cover for {a}+{b}")
    k1, q1 = first
    k2, q2 = second
    if max(k1 + q2, k2 + q1) != bound:
        raise ValueError("Incorrect combined deadline")
    print(f"4 x {height}: {len(goals)} targets covered by {a}+{b}; pairing by round {bound}.")


def replay(work, source, certificate, arguments, expected):
    exe = work / ("check.exe" if sys.platform == "win32" else "check")
    subprocess.run(["g++", "-O3", "-std=c++17", str(HERE / source), "-o", str(exe)], check=True)
    with gzip.open(HERE / certificate, "rb") as packed, (work / "nodes").open("wb") as raw:
        shutil.copyfileobj(packed, raw)
    result = subprocess.run([str(exe), *arguments], cwd=work, text=True,
                            capture_output=True, check=True)
    if expected not in result.stdout:
        raise ValueError(f"Unexpected certificate report: {result.stdout}")
    print(result.stdout.strip(), flush=True)


def main():
    with TemporaryDirectory() as directory:
        work = Path(directory)
        replay(work, "verify_profile.cpp", "cap6_5_10.bin.gz", ["nodes", "10"],
               "Height 6, pairing by 5, all goals hit by 10.")
        replay(work, "verify_profile.cpp", "cap7_6_11.bin.gz", ["nodes", "11"],
               "Height 7, pairing by 6, all goals hit by 11.")
        replay(work, "verify_joint.cpp", "cap8_9_14.txt.gz", ["8", "nodes", "9", "14"],
               "height 8, nodes 909169, branches 16782013, leaf branches 14795409, pairing by 9, all goals hit by 14")
        shutil.copyfile(HERE / "short_roots.txt", work / "short_roots.txt")
        replay(work, "verify_selected.cpp", "short_nodes.txt.gz", ["8", "nodes", "8", "13"],
               "height 8, opening roots 12, nodes 1539240, branches 25642043, leaf branches 21613834, pairing by 8, all goals hit by 13")

    check_join(6, 6, (5, 10), (5, 10), 54, 15)
    check_join(6, 7, (5, 10), (6, 11), 61, 16)
    check_join(7, 7, (6, 11), (6, 11), 68, 17)
    check_join(7, 8, (6, 11), (9, 14), 75, 20)
    with (HERE / "short_roots.txt").open(encoding="ascii") as f:
        starts = [int(row.split()[0]) for row in f]
    # Both reflections are whole-board isometries. In each embedding the
    # eight-row cap faces the seven-row cap, with column labels aligned.
    short = {(xx, yy) for cell in starts
             for x, y in [(cell % 4, cell // 4)]
             for xx in (x, 3 - x) for yy in (y, 14 - y)}
    if len(short) != 44 or max(8 + 11, 6 + 13) != 19:
        raise ValueError("Incorrect conditional bound")
    print("4 x 15: pairing by round 19 for 44 of 60 first Black moves.")
    second_count = 0
    seven_firsts = {(x, y) for x in range(4) for y in range(15)} - short
    for _, y in seven_firsts:
        # Put the first Black move and its reply in the nearer seven-row cap.
        # All twelve short starts are then legal second moves in the empty cap.
        if y == 7:
            raise ValueError("First Black move cannot be assigned to the seven-row cap")
        eight_starts = {(i % 4, 14 - i // 4 if y < 7 else i // 4) for i in starts}
        if len(eight_starts) != 12 or any((yy < 7 if y < 7 else yy > 7) for _, yy in eight_starts):
            raise ValueError("Short starts are outside the chosen eight-row cap")
        second_count += len(eight_starts)
    covered = len(short) * 58 + second_count
    if covered != 2744:
        raise ValueError("Incorrect two-move count")
    print(f"4 x 15: pairing by round 19 for at least {covered} of 3480 ordered Black openings.")
    sys.stdout.flush()
    subprocess.run([sys.executable, "-B", str(HERE / "verify_join_traces.py")], check=True)


if __name__ == "__main__":
    main()
