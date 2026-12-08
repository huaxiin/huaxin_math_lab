"""Reconstruct both eighth-period strip games, then independently replay the proofs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def line_family(anchor):
    for slope in (-1, 0, 1):
        yield slope, frozenset((x, anchor + slope * x) for x in range(4))
    for col in range(4):
        yield None, frozenset((col, anchor + j) for j in range(7))


def shift(subset, dy):
    return frozenset((x, y + dy) for x, y in subset)


def blocked(goal, col, residue):
    return any(x == col and y % 8 == residue for x, y in goal)


def local_goals(col, residue):
    pieces = set()
    for a in range(-6, 14):
        for slope, line in line_family(a):
            if blocked(line, col, residue):
                continue
            tiles = {y // 8 for _, y in line}
            counts = {t: sum(y // 8 == t for _, y in line) for t in tiles}
            largest = max(counts.values())
            owners = sorted(t for t in tiles if counts[t] == largest)
            if col == 1 and slope == 1:
                owner = owners[-1]
            else:
                owner = owners[0]
            if owner == 0:
                pieces.add(frozenset((x, y) for x, y in line if 0 <= y < 8))
    return pieces


def check_geometry(col, residue, pieces):
    translated = {shift(g, offset) for offset in (-8, 0, 8) for g in pieces}
    for a in range(8):
        for _, goal in line_family(a):
            if not blocked(goal, col, residue):
                assert any(fragment <= goal for fragment in translated), (a, goal)
    assert all(0 <= y < 8 and (x != col or y != residue) for g in pieces for x, y in g)


def main():
    with TemporaryDirectory() as temp:
        temp = Path(temp)
        exe = temp / ('check.exe' if sys.platform == 'win32' else 'check')
        subprocess.run(['g++', '-O3', '-std=c++17', str(ROOT/'check_period8.cpp'), '-o', str(exe)], check=True)
        for col, residue, flag in [(0, 1, 0), (1, 0, 2)]:
            pieces = local_goals(col, residue)
            check_geometry(col, residue, pieces)
            archive = ROOT / f'strip8_{col}_{residue}_{flag}.cert.gz'
            expanded = temp / 'strategy.txt'
            with gzip.open(archive, 'rb') as src, expanded.open('wb') as dst:
                shutil.copyfileobj(src, dst)
            masks = sorted(sum(1 << (4*y+x) for x, y in g) for g in pieces)
            result = subprocess.run([str(exe), str(expanded)], input=' '.join(map(str, masks)),
                                    text=True, capture_output=True, check=True)
            print(f'column {col}, forbidden row {residue} mod 8; {result.stdout.strip()}', flush=True)
    print('Both periodic strip defenses verified. Allowed fraction 31/32.')


if __name__ == '__main__':
    main()
