"""Find and independently test small occupied central components on T19."""
from functools import cache
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
OPENING = HERE.parents[1] / "opening"
sys.path.insert(0, str(OPENING))
from geometry import geometry


@cache
def wins(n, family):
    if not family:
        return True
    if any(g.bit_count() < 2 for g in family):
        return False
    active = 0
    for g in family:
        active |= g
    for b in bits(active):
        rem = [g & ~b for g in family]
        demands = {g for g in rem if g.bit_count() == 1}
        if len(demands) > 1:
            return False
        answers = demands or bits(active ^ b)
        if not any(wins(n, minimal(g for g in rem if not g & w)) for w in answers):
            return False
    return True


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask - 1


def minimal(edges):
    out = []
    for e in sorted(set(edges), key=lambda e:(e.bit_count(),e)):
        if not any((f & e) == f for f in out):
            out.append(e)
    return tuple(sorted(out))


def masks(goals, a):
    return tuple(sorted(sum(1 << (4 * (y-a)+x) for x,y in g) for g in goals))


def solve():
    witnesses = {}
    seen = {}
    for m in range(1,5):
        for a in range(19 - m - 9, 10):
            for l,r in product((0,1), repeat=2):
                left, mid, right = geometry(19,a,m,l,r)
                family = minimal(masks(mid,a))
                n = 4*m
                for b in range(n):
                    B = 1 << b
                    absb = 4*a+b
                    if absb in witnesses:
                        continue
                    for w in range(n):
                        if b == w:
                            continue
                        W = 1 << w
                        rem = minimal(g & ~B for g in family if not g & W)
                        if wins(n,rem):
                            witnesses[absb] = dict(cut=a,m=m,left=l,right=r,
                                black=b,white=w,family=list(family))
                            print("first move",absb,(a,m,l,r,b,w),flush=True)
                            break
    return witnesses


def raw_check(witnesses):
    if not witnesses:
        return 0
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/("raw.exe" if sys.platform=="win32" else "raw")
        subprocess.run(["g++","-O3","-std=c++17",str(OPENING/"clean_audit.cpp"),"-o",str(exe)], check=True)
        rows = []
        for _,v in sorted(witnesses.items()):
            a,m,l,r,b,w = (v[t] for t in ("cut","m","left","right","black","white"))
            g = minimal(masks(geometry(19,a,m,l,r)[1],a))
            assert list(g)==v["family"] and a<=9 and 19-a-m<=9
            rows.append(" ".join(map(str,(4*m,1<<b,1<<w,len(g),*g))))
        out = subprocess.run([str(exe)],input="\n".join(rows)+"\n",text=True,
                             capture_output=True,check=True).stdout.splitlines()
        assert len(out)==len(rows) and all(t.split()[0]=="1" for t in out)
        return sum(int(t.split()[1]) for t in out)


if __name__ == "__main__":
    result = solve()
    print("complete first roots", sorted(result), "raw minimax visits",raw_check(result))
    stored=json.loads((HERE/"central-first.json").read_text())
    assert stored=={str(k):v for k,v in result.items()}
