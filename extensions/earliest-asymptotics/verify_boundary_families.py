"""Check the representative boards for exact 76-step deadline progressions.

Place this program, boundary_families.json, and verify.py in the same folder.
For each end the cap is numbered from its outer row, with columns unchanged.
"""
import json
from pathlib import Path

from verify import check_coverage, lift_pair, read_position, require, targets


def restriction(record, start, height):
    period, white, pairs = read_position(record)
    step = 4 * period
    lo = 4 * start
    hi = 4 * (start + height)
    lifted = [lift_pair(pair, period) for pair in pairs]
    copies = range(-1, (start + height) // period + 2)
    stones = {x + j * step - lo for j in copies for x in white
              if lo <= x + j * step < hi}
    dimers = [(a + j * step - lo, b + j * step - lo)
              for j in copies for a, b in lifted
              if lo <= a + j * step < hi and lo <= b + j * step < hi]
    return stones, dimers


def inspect(periodic, row, height):
    k = row['k']
    require(height >= 2 * k + 12, "caps or their windows could overlap")
    stones, pairs = restriction(periodic, row['s'], height)
    lower_end = 4 * k
    upper_end = 4 * (height - k)
    stones = {x for x in stones if lower_end <= x < upper_end}
    pairs = [(a, b) for a, b in pairs if max(a, b) >= lower_end and min(a, b) < upper_end]
    for end in ('lo', 'hi'):
        cap = row[end]
        def position(x):
            require(0 <= x < 4*k, "cap endpoint outside cap")
            if end == 'lo':
                return x
            return 4 * (height - 1 - x // 4) + x % 4
        extra = [position(x) for x in cap['white']]
        require(len(set(extra)) == len(extra) and stones.isdisjoint(extra), "duplicate white")
        stones.update(extra)
        pairs.extend((position(a), position(b)) for a, b in cap['pairs'])
    data = {'height': height, 'white': list(stones), 'pairs': pairs}
    _, stones, pairs = read_position(data)
    count = check_coverage(stones, pairs, targets(height))
    require(len(stones) + len(pairs) <= 2 * height, 'capacity failure')
    require(len(stones) == (10 * height - 60 + 18) // 19, 'weighted lower bound not attained')
    return len(stones), len(pairs), count


def main():
    data = json.loads(Path(__file__).with_name('boundary_families.json').read_text())
    periodic = data['periodic']
    p, whites, dimers = read_position(periodic)
    require((p, len(whites), len(dimers)) == (76, 40, 112), 'unexpected period content')
    # Test every possible starting row, including goals crossing the seam.
    w, m = restriction(periodic, 0, p + 6)
    count = check_coverage(w, m, (g for g in targets(p + 6) if min(g) // 4 < p))
    require(count == 532, 'period target count')
    residues = set()
    for row in data['caps']:
        h = row['h']
        require(h % p not in residues, 'duplicate height class')
        residues.add(h % p)
        w, m, count = inspect(periodic, row, h)
        w2, m2, _ = inspect(periodic, row, h+p)
        require((w, m) == (row['w'], row['m']), 'base counts')
        require((w2-w, m2-m) == (40, 112), 'growth counts')
        print(f'h={h}, e={w}, dimers={m}, checked {count} targets')
    print('Verified', len(residues), 'distinct progressions.')


if __name__ == '__main__':
    main()
