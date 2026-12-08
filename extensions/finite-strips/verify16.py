"""Replay the certificates after extracting the zip. Needs Python 3.10+ and g++."""
import gzip
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent


def geometry():
    def ordinary(height):
        targets = [
            frozenset((x, y + slope * x) for x in range(4))
            for y in range(height) for slope in (-1, 0, 1)
            if 0 <= y + 3 * slope < height
        ]
        targets += [
            frozenset((x, y + j) for j in range(7))
            for x in range(4) for y in range(height - 6)
        ]
        return targets

    caps = ordinary(8)
    caps += [frozenset((x, t) for t in range(4)) for x in range(4)]
    caps += [frozenset(points) for points in (
        ((2, 0), (1, 1), (0, 2)), ((1, 0), (2, 1), (3, 2)), ((1, 0), (0, 1))
    )]
    embedded = [
        frozenset((x, 7 - t if side == 0 else 8 + t) for x, t in goal)
        for side in (0, 1) for goal in caps
    ]
    targets = ordinary(16)
    if len(set(caps)) != 33 or len(set(targets)) != 82:
        raise ValueError("Wrong number of targets")
    if not all(any(local <= goal for local in embedded) for goal in targets):
        raise ValueError("Uncovered ordinary target")
    print("Geometry: two disjoint 8-row caps cover all 82 ordinary targets.", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O so assertions in the opening check are enabled.")
    geometry()
    with TemporaryDirectory() as temp:
        work = Path(temp)
        exe = work / ("check.exe" if os.name == "nt" else "check")
        for source, data, args in [
            ("verify_joint.cpp", "cap8_9_14.txt.gz", ["8", "nodes", "9", "14"]),
            ("verify_selected.cpp", "short_nodes.txt.gz", ["8", "nodes", "8", "13"]),
            ("verify_lower16.cpp", None, []),
        ]:
            print("Checking", source, flush=True)
            subprocess.run(["g++", "-O3", "-std=c++17", str(ROOT / source), "-o", str(exe)], check=True)
            if data:
                with gzip.open(ROOT / data, "rb") as src, (work / "nodes").open("wb") as dest:
                    shutil.copyfileobj(src, dest)
                if source == "verify_selected.cpp":
                    shutil.copyfile(ROOT / "short_roots.txt", work / "short_roots.txt")
            else:
                shutil.copyfile(ROOT / "black-prefix.tsv", work / "black-prefix.tsv")
                shutil.copyfile(ROOT / "black-policy.tsv", work / "black-policy.tsv")
            subprocess.run([str(exe), *args], cwd=work, check=True)

    subprocess.run([sys.executable, str(ROOT / "verify_opening_order.py"), str(ROOT)], check=True)
    for name in ("trace22-short.json", "trace22.json", "trace22-online.json"):
        witness = ROOT / name
        print("Replaying", witness.name, flush=True)
        subprocess.run([sys.executable, str(ROOT / "verify_trace22.py"),
                        str(ROOT / "cap8_9_14.txt.gz"), str(witness), str(ROOT / "short_roots.txt")], check=True)
    print("All checks passed.", flush=True)


if __name__ == "__main__":
    main()
