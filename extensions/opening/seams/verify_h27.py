"""Verify the new h=27 opening positions against board geometry and response trees."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FIRST_BLACK = (1, 13)
FIRST_WHITE = (2, 13)


def lines(start, stop):
    return {
        frozenset((x + k*dx, y + k*dy) for k in range(n))
        for x in range(4) for y in range(start, stop)
        for dx, dy, n in ((0, 1, 7), (1, 0, 4), (1, 1, 4), (1, -1, 4))
        if 0 <= x+(n-1)*dx < 4 and start <= y+(n-1)*dy < stop
    }


def end_targets(start, stop, lower, reflected):
    """One strengthened end faces the middle. Coordinates follow the earlier opening audit."""
    cap = lines(start, stop)
    seam = [[(x, i) for i in range(4)] for x in range(4)]
    seam += [[(2, 0), (1, 1), (0, 2)], [(1, 0), (2, 1), (3, 2)], [(1, 0), (0, 1)]]
    for shape in seam:
        cap.add(frozenset((3-x if reflected else x, stop-1-i if lower else start+i)
                          for x, i in shape))
    return cap


def require(condition, message):
    if not condition:
        raise ValueError(message)


def roots_for(record):
    b, w, cut, upper, reflected, thresholds, ties = record
    b, w = tuple(b), tuple(w)
    require(4 <= cut <= 13 < upper <= 23 and upper-cut <= 16, 'invalid cut heights')
    require(reflected in (0, 1) and len(thresholds) == 4 and
            all(1 <= v <= 7 for v in thresholds) and 0 <= ties < 4, 'invalid seam data')
    require(0 <= b[0] < 4 and 0 <= b[1] < 13 and
            0 <= w[0] < 4 and 0 <= w[1] < upper and
            len({b, w, FIRST_BLACK, FIRST_WHITE}) == 4, 'illegal opening')
    top = end_targets(upper, 27, False, reflected)
    all_lines = lines(0, 27)
    require(len(all_lines) == 159, 'ordinary board enumeration')
    groups = [set(), set()]
    for goal in all_lines:
        if any(target <= goal for target in top):
            continue
        low = frozenset((x, y) for x, y in goal if y < cut)
        mid = frozenset((x, y) for x, y in goal if cut <= y < upper)
        require(low or mid, 'unassigned full goal')
        if not low or not mid:
            choose_low = bool(low)
        elif len(goal) == 7:
            x, _ = min(goal)
            choose_low = len(low) >= thresholds[x]
        elif len(low) != len(mid):
            choose_low = len(low) > len(mid)
        else:
            pts = sorted(goal)
            require(len(low) == len(mid) == 2 and pts[0][1] != pts[-1][1], 'not a split diagonal')
            positive = int(pts[0][1] < pts[-1][1])
            choose_low = bool(ties & (1 << positive))
        groups[0 if choose_low else 1].add(low if choose_low else mid)
    roots = []
    for origin, family in zip((0, cut), groups):
        if origin == 0 and b[1] >= cut:
            # Additional White squares in this untouched-by-Black cap can be ignored.
            if any(all(any(t <= g for t in end_targets(0, cut, True, flip)) for g in family)
                   for flip in (0, 1)):
                continue
        raw = {sum(1 << (4*(y-origin)+x) for x, y in goal-{FIRST_BLACK, b})
               for goal in family if not goal & {FIRST_WHITE, w}}
        require(all(mask.bit_count() >= 2 and mask.bit_length() <= 64 for mask in raw),
                'unguarded immediate threat or oversized family')
        if raw:
            roots.append(tuple(sorted(raw)))
    return roots


def digest(root):
    return hashlib.sha256(' '.join(map(str, root)).encode('ascii')).hexdigest()[:20]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extensions', type=Path, default=HERE.parents[1],
                        help='repository extensions directory')
    args = parser.parse_args()
    original = json.loads((args.extensions/'opening'/'responses.json').read_text())
    old = {tuple(b) for b, _ in original}
    require(len(old) == 52, 'initial 52-position list')
    records = json.loads((HERE/'responses.json').read_text())
    new, games = set(), {}
    for record in records:
        x, y = record[0]
        pair = {(x, y), (x, 26-y)}
        require(len(pair) == 2 and not pair & (old | new), 'duplicate of an existing or reflected opening')
        new.update(pair)
        for root in roots_for(record):
            key = digest(root)
            require(key not in games or games[key] == root, 'hash collision')
            games[key] = root
    require(len(new) == 24 and len(old | new) == 76, 'declared opening total')
    require(set(p.stem for p in (HERE/'trees').glob('*.gz')) == set(games), 'missing or surplus proof files')
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        exe = folder/('check.exe' if sys.platform == 'win32' else 'check')
        subprocess.run(['g++', '-std=c++17', '-O2', str(args.extensions/'period8'/'check_period8.cpp'),
                        '-o', str(exe)], check=True)
        nodes = branches = 0
        for key, root in sorted(games.items()):
            path = folder/'proof.txt'
            with gzip.open(HERE/'trees'/(key+'.gz'), 'rb') as archive, path.open('wb') as output:
                shutil.copyfileobj(archive, output)
            checked = subprocess.run([str(exe), str(path)], input=' '.join(map(str, root)),
                                     text=True, capture_output=True, check=True).stdout
            match = re.fullmatch(r'(\d+) local goals; (\d+) proof nodes; (\d+) branches verified\.\s*', checked)
            require(match is not None and int(match[1]) == len(root), 'unexpected checker output')
            nodes += int(match[2])
            branches += int(match[3])
    print(f'{len(new)} new B2 squares with vertical reflections; {len(old | new)}/106 including earlier openings.')
    print(f'{len(games)} supplementary local games; {nodes} proof nodes; {branches} Black moves checked.')


if __name__ == '__main__':
    main()
