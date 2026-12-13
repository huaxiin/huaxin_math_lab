"""Exact frontier calculations for the 4-column auxiliary seven-in-a-row game.

No third-party Python packages. Use Python 3.10 or later. A mark in the tail
is indexed by 4*y+x from the cut, independent of the length of the free part.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import json
import os
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent


def check(b, reason):
    if not b:
        raise ValueError(reason)


def cells(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t


def reflect(m):
    return sum(1 << (i ^ 3) for i in cells(m))


def simplify(goals):
    result = []
    for t in sorted(set(goals)):
        if not any(u & t == u for u in result):
            result.append(t)
    return tuple(result)


@lru_cache(None)
def edges(h):
    ans = []
    for y in range(h):
        for x in range(4):
            for dx, dy, length in ((1, 0, 4), (1, 1, 4), (-1, 1, 4), (0, 1, 7)):
                if 0 <= x + (length-1)*dx < 4 and y + (length-1)*dy < h:
                    ans.append(sum(1 << (4*(y+j*dy)+x+j*dx) for j in range(length)))
    check(len(ans) == len(set(ans)) == h+2*max(h-3, 0)+4*max(h-6, 0), 'edge count')
    return tuple(ans)


@lru_cache(None)
def boundary(h):
    mask = (1 << (4*h))-1
    return tuple((e & mask, e >> (4*h)) for e in edges(h+6) if e & mask)


pieces = sorted({b for a,b in boundary(6) if b})
check(len(pieces) == 28, 'cut has 24 vertical pieces of lengths 1 to 6 and four further diagonal pieces')
check(len([b for a,b in boundary(6) if b]) == 30, '30 crossing windows')


@lru_cache(None)
def core(x):
    s = 0
    for t in pieces:
        if t & x == t:
            s |= t
    return s


def legal(x):
    return all(g & x != g for g in edges(6))


def families():
    unions = {0}
    for t in pieces:
        unions.update([x | t for x in unions])
    solid = sorted(x for x in unions if legal(x))
    check(len(unions) == 5266 and len(solid) == 2481, 'fixed frontier count')
    check(all(core(x) == x for x in solid), 'canonical form')
    singles = {(core(x ^ (1 << i)), x) for x in solid for i in cells(x)}
    check(len(singles) == 23434, 'one-site frontier count')
    return solid, sorted(singles)


def canon(t):
    return min(t, tuple(reflect(x) for x in t))


def game(h, t):
    # t is the pair of normalized black masks if the free mark becomes
    # white and if it becomes black. Equal masks encode a fixed context.
    a, b = t
    p = 1 << (4*h)
    return simplify(u if v & a == v else u | p
                    for u, v in boundary(h) if v & b == v)


def actual(h, rows):
    # Includes all targets of the tail. No boundary compression is used.
    text = ''.join(rows)
    check(set(text) <= set('XO.') and all(len(t) == 4 for t in rows), 'tail')
    b = sum(1 << (4*h+i) for i, c in enumerate(text) if c == 'X')
    w = sum(1 << (4*h+i) for i, c in enumerate(text) if c == 'O')
    return simplify(g & ~b for g in edges(h+len(rows)) if not g & w)


def matchings(j):
    return tuple(v for v in j if v.bit_count() == 1)


class Judge:
    def __init__(self, exe, bits=18, rounds=2):
        self.proc = subprocess.Popen([exe, str(bits), str(rounds)], text=True,
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.sent = 0
        self.nodes = 0
        self.search = 0

    def close(self):
        self.proc.stdin.close()
        check(self.proc.wait() == 0, 'judge exited with failure')

    @lru_cache(maxsize=120000)
    def defend(self, q):
        if not q:
            return True
        if any(e.bit_count() < 2 for e in q):
            return False
        check(max(q).bit_length() <= 64, 'board too large')
        self.sent += 1
        name = 'g'+str(self.sent)
        print(name, len(q), *q, file=self.proc.stdin, flush=True)
        a = self.proc.stdout.readline().split()
        check(len(a) == 6 and a[0] == name and a[1] in ('1', '-1'), ('malformed result', a))
        self.nodes, self.search = int(a[3]), int(a[4])
        return a[1] == '1'

    @lru_cache(maxsize=60000)
    def score(self, q):
        # +1 means White wins even as second player, -1 means Black
        # wins even as second player, 0 means the player to move wins.
        if self.defend(q):
            return 1
        if 0 in q:
            return -1
        force = matchings(q)
        if len(force) > 1:
            return -1
        marks = set().union(*(set(cells(e)) for e in q))
        for i in cells(force[0]) if force else sorted(marks):
            if self.defend(tuple(t for t in q if not t & (1 << i))):
                return 0
        return -1

    def stats(self):
        return f'{self.sent} queries, {self.nodes} expanded nodes, {self.search} positions'


def table(vals):
    d = Counter(vals)
    check(set(d) <= {-1, 0, 1}, 'outcome')
    return [d[1], d[0], d[-1]]

UNBALANCED = {
   5: ['XX.O', 'XXOX', 'XXOO', 'XOOO'],
   6: ['XXOX', 'XXOX', '.XOX', 'XXOX', 'XOOO'],
   7: ['XXXO', 'X.O.', 'XXOO'],
   8: ['XO.X', 'XXOX', 'XOOX', 'XOOO'],
}
BALANCED = {
   5: ['XX.O', 'XXOX', 'XX.O', 'XOXO', 'OOOO'],
   6: ['XXOX', 'XXOX', '.XOX', 'XXOX', 'XO.O', 'OXOO', 'OOOO'],
   7: ['XXXO', 'X.O.', 'XXXO', 'OOOO'],
   8: ['XO.X', 'XXOX', 'X.OX', 'XXOO', 'OOOO'],
}


def gaps(judge):
    for k, row in UNBALANCED.items():
        w = BALANCED[k]
        # A gap with two empty exterior cells is possible with equal
        # counts of black and white. At heights 5, 6 and 8 one is idle.
        text = ''.join(w)
        check(text.count('X') == text.count('O') and text.count('.') == 2, 'parity')
        for h in (k-1, k):
            q = actual(h, row)
            check(not any(e == 0 for e in q), 'previous black win')
            check(q == actual(h,w), 'padding changed the residual family')
            check(judge.defend(q) == (h == k-1), ('wrong direction', h, row))
        print('PASS', k-1, 'to', k, 'from', '/'.join(row), 'or', '/'.join(w), flush=True)


def fixed(judge, solid, h):
    rep = {min(x,reflect(x)) for x in solid}
    vals = {x:judge.score(game(h,(x,x))) for x in sorted(rep)}
    return {x:vals[min(x,reflect(x))] for x in solid}


def live(judge, x, v, h):
    a,b = x
    if v[a] == v[b]:
        return v[a]
    if v[a] == 1 and v[b] == -1:
        return 0
    check((v[a],v[b]) in ((1,0), (0,-1)), 'monotonicity')
    t = judge.score(game(h,x))
    check(v[b] <= t <= v[a], 'value outside the two limits')
    return t


def verify(judge, lo, hi):
    solid, one = families()
    reps = sorted({canon(x) for x in one})
    check(len(reps) == 11717, 'reflection count')
    print('PASS 2481 fixed, 23434 one-site, 11717 up to reflection', flush=True)
    prev = prev1 = None
    for k in range(lo,hi+1):
        frozen = fixed(judge,solid,k)
        print('Fixed',k,table(frozen.values()),judge.stats(), flush=True)
        if k >= 4:
            check(table(frozen.values()) == [578,1106,797], 'frozen profile')
        if prev is not None:
            check(all(frozen[x] <= prev[x] for x in solid), 'fixed restriction')
            if k >= 5:
                check(frozen == prev, 'frozen difference')
        prev = frozen
        if k < 4:
            continue
        now = {x:live(judge,x,frozen,k) for x in reps}
        print('Live',k,table(now.values()),judge.stats(), flush=True)
        if k in EXPECTED:
            check(table(now.values()) == EXPECTED[k], 'one-site profile')
        if prev1 is not None:
            check(all(now[x] <= prev1[x] for x in reps), 'live restriction')
            diffs = [(t,prev1[t],now[t]) for t in reps if prev1[t] != now[t]]
            print('Changes',k-1,k,Counter((a,b) for t,a,b in diffs),flush=True)
            if k in (5,6,7,8):
                check(len(diffs) == {5:22,6:1,7:0,8:1}[k], 'difference count')
        prev1 = now
    return {(x,x):prev[x] for x in solid},{x:prev1[canon(x)] for x in one} if prev1 is not None else None


EXPECTED = {4:[3425,5574,2718],5:[3407,5588,2722],6:[3406,5589,2722],7:[3406,5589,2722],8:[3405,5590,2722]}

def dominates(x,y):
    return x[0]&y[0] == y[0] and x[1]&y[1] == y[1]


def extreme(states):
    terms = sorted(states, key=lambda t:t[0].bit_count()+t[1].bit_count(), reverse=True)
    ans = []
    for t in terms:
        if not any(dominates(s,t) for s in ans):
            ans.append(t)
    return sorted({canon(t) for t in ans})


def propagate(j, h, old, use=(-1,0,1), verbose=False):
    # A longer blank board is at least as good for Black. Descend
    # the poset from the maxima of each set that White wants to keep.
    out = dict(old)
    work = 0
    for level in (1,0):
        if level not in use:
            continue
        pending = {x for x,v in old.items() if v >= level and out[x]>=level}
        while pending:
            top = extreme(pending)
            good = set()
            for x in top:
                v = j.score(game(h,x))
                work += 1
                check(v <= old[x], 'height restriction')
                if v >= level:
                    good.update((x, tuple(reflect(t) for t in x)))
                else:
                    pending.remove(x)
                    pending.discard(tuple(reflect(t) for t in x))
                    out[x] = out[tuple(reflect(t) for t in x)] = v
                    if verbose:
                        print('change',h,x,old[x],v,j.stats(),flush=True)
            pending = {y for y in pending if not any(dominates(x,y) for x in good)}
    return out, work


def full_check(j, include_nine_live=False):
    base, old = verify(j,4,7)
    fixed8, _ = propagate(j,8,base)
    check(fixed8 == base,'height eight frozen')
    print('Frozen 8',table(fixed8.values()),j.stats(),flush=True)
    x, work = propagate(j,8,old,verbose=True)
    reps = {canon(t) for t in x}
    new = [t for t in reps if old[t]!=x[t]]
    check(len(new)==1 and x[new[0]]==0 and old[new[0]]==1,'height eight one-mark')
    check(table(x[t] for t in reps) == EXPECTED[8], 'height eight totals')
    print('One 8',table(x[t] for t in reps),work,j.stats(),flush=True)
    fixed9, work = propagate(j,9,fixed8)
    check(fixed9 == base,'height nine frozen')
    print('Frozen 9',table(fixed9.values()),work,j.stats(),flush=True)
    if include_nine_live:
        x9, work = propagate(j,9,x,verbose=True)
        check(x9 == x,'height nine one-mark differs from height eight')
        print('One 9',table(x9[t] for t in reps),work,j.stats(),flush=True)


def layers(j, lo, live_hi, fixed_hi):
    solid, one = families()
    reps = sorted({canon(t) for t in one})
    v = fixed(j,solid,lo)
    v = {(x,x):v[x]for x in v}
    u = None
    for h in range(lo,fixed_hi+1):
        if h!=lo:
            v, _ = propagate(j,h,v,verbose=True)
        print('Frozen',h,table(v.values()),j.stats(),flush=True)
        if h>live_hi:continue
        check(h>=4,'wrong starting height')
        if h==lo:
            vv = {x:v[x,x]for x in solid}
            a = {x:live(j,x,vv,h) for x in reps}
            u = {x:a[canon(x)]for x in one}
        else:
            u, work = propagate(j,h,u,verbose=True)
            print('cost',work,flush=True)
        print('One',h,table(u[x]for x in reps),j.stats(),flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--judge', type=Path, help='use a previously compiled executable')
    parser.add_argument('--from-height', type=int, default=4)
    parser.add_argument('--to-height', type=int, help='exhaustive through this height instead of default verification')
    parser.add_argument('--bits',type=int, default=18)
    parser.add_argument('--examples',action='store_true')
    parser.add_argument('--include-nine-live',action='store_true',
                        help='also compare the one-site frontier at heights 8 and 9')
    args = parser.parse_args()
    if args.include_nine_live and (args.examples or args.to_height is not None):
        parser.error('--include-nine-live extends the default check only')
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        exe = args.judge
        if exe is None:
            exe = Path(d)/('judge.exe' if os.name == 'nt' else 'judge')
            subprocess.run([os.environ.get('CXX','g++'), '-std=c++17','-O3','-march=native',
                            ROOT/'judge.cpp','-o',exe],check=True)
        judge = Judge(str(exe.resolve()),args.bits)
        try:
            gaps(judge)
            if not args.examples:
                if args.to_height is None:
                    full_check(judge,args.include_nine_live)
                else:
                    verify(judge,args.from_height,args.to_height)
            print('PASS',judge.stats(),'seconds',round(time.monotonic()-start,2),flush=True)
        finally:
            judge.close()


if __name__ == '__main__':
    main()

