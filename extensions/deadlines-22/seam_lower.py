"""Disjoint seams: finite lower certificates and checks of the series.
The upper bound is independently implemented by seam.cpp.
"""
from collections import Counter
from itertools import combinations, product


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def cell(x, y):
    require(0 <= x < 4 and -6 <= y < 6, 'cell outside the seam')
    return 1 << (4*(y+6)+x)


def group(*points):
    out = 0
    for p in points:
        c = cell(*p)
        require(not out & c, 'repeated coordinate')
        out |= c
    return out


def goals():
    vertical = [group(*[(x, r+i) for i in range(7)])
                for x in range(4) for r in range(-6, 0)]
    diagonal = [group(*[(x, r+(x if s else 3-x)) for x in range(4)])
                for s in range(2) for r in range(-3, 0)]
    require(len(set(vertical+diagonal)) == 30, 'expected thirty targets')
    return diagonal + vertical


def minimal(family, budget):
    """Branch at an unhit target. A minimal solution is never skipped."""
    seen, output = set(), set()

    def search(w):
        if w in seen:
            return
        seen.add(w)
        missing = [f for f in family if not f & w]
        if not missing:
            private = {f & w for f in family if (f & w).bit_count() == 1}
            if len(private) == w.bit_count():
                output.add(w)
            return
        if w.bit_count() == budget:
            return
        f = min(missing, key=int.bit_count)
        while f:
            p = f & -f
            f -= p
            search(w | p)
    search(0)
    return output


def blocks(available, occupied, endpoints):
    pairs = [group(a, b) for a, b in endpoints]
    for p in pairs:
        require(p.bit_count() == 2 and not p & occupied, 'conflicting pair')
        occupied |= p
    require(all(any(t & p == p for p in pairs) for t in available),
            'an unblocked transversal remains')


def check_lower():
    ts = minimal(goals(), 7)
    hist = Counter(t.bit_count() for t in ts)
    require(hist == {4: 2, 5: 16, 6: 374, 7: 2732}, hist)
    letters = dict(zip('abcdefgh', (cell(x, y) for y in (-1, 0) for x in range(4))))
    as_mask = lambda s: sum(letters[c] for c in s)
    windows = [as_mask(('abcdefgh'*2)[i:i+4]) for i in range(8)]
    require(all(any(t & p == p for p in windows) for t in ts if t.bit_count() <= 5),
            'four consecutive central sites')
    table = [('ab', 'c', 'ef', 'gh'), ('ac', 'b', 'ef', 'gh'),
             ('ad', 'b', 'ef', 'gh'), ('ae', 'b', 'cd', 'fg')]
    for w, b, l, r in table:
        require(len(set(w+b+l+r)) == 7, 'table repeats a site')
        require(all(any(t & as_mask(p) == as_mask(p) for p in [b, l, r])
                    for t in windows), 'uncovered cyclic window')
    key = cell(1, -1)
    single = [t for t in ts if t.bit_count() <= 6 and not t & key]
    blocks(single, key, [
        ((1,-2),(3,-2)), ((0,-2),(3,-1)), ((2,-1),(0,0)),
        ((1,0),(2,0)), ((2,-2),(3,0)), ((0,-1),(3,1)), ((3,-3),(0,2))])
    double = group((1,-1), (1,0))
    two = {t for t in single if not t & double}
    left = group((3,-3), (0,-1), (2,-1), (1,1), (3,1))
    right = group((3,-2), (0,0), (2,0), (1,-2), (3,2))
    require(not left & right, 'disjoint cores')
    require(two == ({left | cell(1,y) for y in range(-6,-1)} |
                    {right | cell(1,y) for y in range(1,6)}), 'ten six-stone sets')
    for p, q in combinations([1 << j for j in range(48)
                               if not (1 << j) & double], 2):
        require(all((g & ~(p|q)).bit_count() >= 3 for g in [left, right]),
                'two initial free white moves')
    triple = double | cell(0,-1)
    three = [t for t in ts if not t & triple]
    require(len(three) == 470, 'triple count')
    blocks(three, triple, [
        ((0,0),(2,0)), ((2,-1),(3,-1)), ((3,0),(2,1)), ((1,1),(3,1)),
        ((0,-2),(3,2)), ((1,-2),(0,1)), ((0,-3),(3,-3))])
    print('PASS transversals:', sorted(hist.items()), 'two and three:', len(two), len(three))


def coefficients(max_n=8):
    # x marks seams, u black stones, v the full blocking budget.
    # State=(number of preplacements, exponent of v, parity, used triple).
    dp = Counter({(0, 0, 0, 0): 1})
    for n in range(max_n+1):
        white, black = Counter(), Counter()
        nxt = Counter()
        for (j, m, p, t), weight in dp.items():
            white[j, m] += weight
            if not t:
                black[j, m+p] += weight
            for a in range(4-t):
                nxt[j+a, m+6+(p+1+a)//2, (p+1+a)%2, t+int(a==3)] += weight
        direct_white, direct_black = Counter(), Counter()
        for word in product(range(4), repeat=n):
            t = word.count(3)
            j = sum(word)
            if t <= 1:
                direct_white[j, 6*n+(n+j)//2] += 1
            if not t:
                direct_black[j, 6*n+(n+j+1)//2] += 1
        require(white == direct_white and black == direct_black, 'transfer matrix')
        require(sum(black.values()) == 3**n, 'black profiles')
        require(sum(white.values()) == 3**n + (n*3**(n-1) if n else 0), 'white profiles')
        dp = nxt
    print('PASS generating series through n =', max_n)


if __name__ == '__main__':
    check_lower()
    coefficients()

