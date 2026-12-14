"""Independent seam test for the four-column seven-in-a-row game.
Usage: python -B seams.py [path/to/strip28/states.dat]
Python 3.10+, standard library only. No strategy search.
"""
from pathlib import Path
from itertools import product
from collections import Counter
import sys

base = Path(__file__).resolve().parent
default = base / "states.dat"
src = Path(sys.argv[1]) if len(sys.argv) > 1 else default
states = [tuple(map(int, s.split())) for s in src.read_text().splitlines() if s.strip()]
assert len(states) == len(set(states)) == 66

def swap(d):
    return (0, 2, 1, 3)[d]

def bar(a):
    return tuple(8-i for i in a[:4]) + (3-swap(a[4]),)

def mirror(a):
    return a[:4][::-1] + (swap(a[4]),)

def key(a):
    # Smaller p (shorter vertical prefix) and more pair bits = stronger.
    return a[:4] + (1-(a[4]&1), 1-((a[4]>>1)&1))

def stronger(a,b):
    return all(x <= y for x,y in zip(key(a),key(b)))

def covers(a,b):
    # 24 vertical sevens. For each split, one side has a protected prefix.
    for c, t in product(range(4), range(1,7)):
        if t < a[c] and 7-t < b[c]:
            return False
    # Each side protects both triples, so all four 1+3 or 3+1 diagonal
    # crossings are covered. The remaining two are 2+2 with opposite bits.
    return bool((a[4]&1 or b[4]&2) and (a[4]&2 or b[4]&1))

def targets(a):
    f = [set(range(i, 4*a[i], 4)) for i in range(4)]
    f.extend([{2,5,8},{1,6,11}])
    if a[4]&1: f.append({1,4})
    if a[4]&2: f.append({2,7})
    return f

# Rows -1 and 0 touch the seam. Enumerate the actual split lines separately.
def crossing(start, dy, dx, size):
    points = [(start+dy*j,dx*j) for j in range(size)]
    return ({x+4*(-1-y) for y,x in points if y<0},
            {x+4*y for y,x in points if y>=0})

lines = [(set(range(c, 4*t, 4)), set(range(c,4*(7-t),4)))
         for c,t in product(range(4),range(1,7))]
lines += [crossing(-s,1,1,4) for s in range(1,4)]
lines += [crossing(s-1,-1,1,4) for s in range(1,4)]
assert len(lines)==30
def geometric(a,b):
    f,g = targets(a),targets(b)
    return all(any(t<=x for t in f) or any(t<=y for t in g) for x,y in lines)

def rank2(rows):
    pivots = {}
    for row in rows:
        bits = sum(int(v)<<i for i,v in enumerate(row))
        while bits:
            i = bits.bit_length()-1
            if i not in pivots:
                pivots[i] = bits
                break
            bits ^= pivots[i]
    return len(pivots)

assert {bar(a) for a in states} == {mirror(a) for a in states} == set(states)
for a,b in product(states,repeat=2):
    assert geometric(a,b) == covers(a,b) == stronger(a,bar(b))
order = sorted(states,key=key)
K = [tuple(covers(a,b) for b in order) for a in order]
Z = [tuple(covers(a,bar(b)) for b in order) for a in order]
assert all(Z[i][i] and not any(Z[i][:i]) for i in range(len(order)))
assert len(set(K))==rank2(K)==66
print("ordered tests:",len(K)**2, "compatible:",sum(map(sum,K)))
print("distinct rows:",len(set(K)), "rank GF(2):",rank2(K))
print("reordered columns give unit upper triangle; rank 66 over every field")
print("mirror orbits:",len({min(a,mirror(a)) for a in order}))
print("mirror and complement orbits:",len({min(a,mirror(a),bar(a),mirror(bar(a))) for a in order}))
print("counts of compatible partners:",dict(sorted(Counter(map(sum,K)).items())))
for n in (1,2,3,10):
    print(n,"independent ordered seams:",66**n,"row types;",(66**n-1).bit_length(),"fixed-length one-way bits")
print("These are formal coverage tests. They do not certify playable strategies.")
