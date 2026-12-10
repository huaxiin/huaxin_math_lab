"""Check periodic and finite favorable witnesses using only Python's standard library."""
from itertools import product
from pathlib import Path
import json
from math import ceil

root = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
template = json.loads((root.parent / "extremal" / "period76.json").read_text())
p = template["period"]
assert p == 76
white = {(v % 4, v // 4) for v in template["white"]}
pairs = [((x, y), (x+dx*k, y+dy*k)) for x, y, dx, dy, k in template["pairs"]]
occupied = [(x, y % p) for edge in pairs for x, y in edge]
assert all(0 <= x < 4 for x, y in occupied)
assert len(white) == 40 and len(set(occupied)) == len(occupied) == 224
assert white.isdisjoint(occupied)

def goal_types(y):
    for x in range(4):
        yield {(x, y+i) for i in range(7)}
    for d in (-1, 0, 1):
        yield {(x, y+x*d) for x in range(4)}

lifted = [{(x, y+i*p) for x, y in edge} for edge in pairs for i in (-1, 0, 1)]
for y in range(p):
    for g in goal_types(y):
        assert any((x, z % p) in white for x, z in g) or any(edge <= g for edge in lifted)

rowwhite = [0]*p
for x, y in white:
    rowwhite[y] += 1
by_span = {}
for (x, y), (a, b) in pairs:
    span = abs(y-b)
    by_span.setdefault(span,[0]*p)[min(y,b)%p] += 1
assert max(by_span) <= 6

def interval(A, start, count):
    q,r = divmod(max(count,0), p)
    return sum(A)*q+sum(A[(start+j)%p] for j in range(r))

def best(h):
    accepted=[]
    for y in range(p):
        w=interval(rowwhite,y,h)
        # For a pair with span d its lower row has exactly h-d allowed locations.
        count=sum(interval(A,y,h-d) for d,A in by_span.items())
        if 2*w+2*count<=4*h:
            accepted.append(w)
    return min(accepted)

# For h>=6, adding 76 raises the white and pair counts by 40 and 112
# respectively, and raises the number of unused cells by the same 40.
uppers={h:best(h) for h in range(1,152)}
for h,e in uppers.items():
    assert 19*e <= 10*h
    if h>=82: assert e==uppers[h-p]+40
    if 46<=h<=121: assert 238*e<145*h-1074
assert 145*p-238*40>0
print("532 target residues; floor(10h/19) certified for every height; separation for h>=46.")

for file in sorted(root.glob("height*-round*.json")):
    data=json.loads(file.read_text())
    h=data["height"]
    g=[{4*y+x for x,y in goal} for z in range(h) for goal in goal_types(z)
       if all(0<=y<h for _,y in goal)]
    b,w=data["black"],data["white"]
    e=[frozenset(edge) for edge in data["pairs"]]
    occ=list(b)+list(w)+[v for edge in e for v in edge]
    assert all(len(edge)==2 for edge in e) and len(b)==len(w)
    assert len(set(occ))==len(occ) and set(occ)<=set(range(4*h))
    assert all(not goal<=set(b) and (not set(w).isdisjoint(goal) or any(edge<=goal for edge in e)) for goal in g)
    print(f"T_{h}: e <= {len(w)}, {len(g)} targets")
