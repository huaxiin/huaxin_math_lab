"""Replay the one-ended roots and recompute the first-move cover of the 17-row tile."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import gzip
import json
import re
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent


def ordinary(h):
    goals = []
    for y in range(h):
        for x in range(4):
            for dx, dy, length in ((1,0,4),(1,1,4),(1,-1,4),(0,1,7)):
                endx, endy = x+(length-1)*dx, y+(length-1)*dy
                if 0 <= endx < 4 and 0 <= endy < h:
                    goals.append(sum(1 << (4*(y+j*dy)+x+j*dx) for j in range(length)))
    return goals


def cap(h):
    goals = ordinary(h)
    goals.extend(sum(1 << (4*y+x) for y in range(4)) for x in range(4))
    goals.extend(sum(1 << (4*y+x) for x,y in line) for line in [
        [(1,0),(0,1)], [(2,0),(1,1),(0,2)], [(1,0),(2,1),(3,2)]])
    return goals


def check_seam(a,b):
    # Both local row coordinates count away from the same seam.
    tiles=[]
    for size,lower in ((a,True),(b,False)):
        for g in cap(size):
            lifted=0
            for i in range(4*size):
                if not (g>>i)&1:
                    continue
                y=a-1-i//4 if lower else a+i//4
                lifted |= 1 << (4*y+i%4)
            tiles.append(lifted)
    targets=ordinary(a+b)
    assert all(any((g&f)==f for f in tiles) for g in targets)
    return len(targets)


def verify_data(data):
    families = data["families"]
    roots = {int(b): record for b,record in data["one_ended_roots"].items()}
    used = set()
    def split(record, blacks, whites):
        c = record["cut"]
        assert 0 <= c < 9
        leftkey,rightkey = record["halves"]
        used.update((leftkey,rightkey))
        l,r = families[leftkey],families[rightkey]
        if c == 0:
            assert not r
            assert all(0<g<1<<36 for g in l)
            goals = l
        else:
            assert all(0<g<1<<(4*c) for g in l)
            assert all(0<g<1<<(4*(9-c)) for g in r)
            goals = l + [g << (4*c) for g in r]
        bmask = sum(1<<z for z in blacks)
        wmask = sum(1<<z for z in whites)
        assert all(g.bit_count() >= 2 and not (g & (wmask | bmask)) for g in goals)
        for g in cap(9):
            if not g & wmask:
                assert any((g & f) == f for f in goals)
    for first,record in roots.items():
        w=record["white"]
        assert 0<=first<36 and 0<=w<36 and w!=first
        if "replies" not in record:
            split(record,[first],[w])
            continue
        replies={int(k):z for k,z in record["replies"].items()}
        assert set(replies)==set(range(36))-{first,w}
        for b,reply in replies.items():
            assert all(g & ~((1<<first)|(1<<b)) for g in cap(9))
            v=reply["white"]
            assert 0<=v<36 and v not in (b,first,w)
            split(reply,[first,b],[w,v])
    assert used == set(families)
    # Select one complete tiling after the first real black, using the
    # nine-row side containing it. Both caps share the same column reflection.
    covered=set()
    for top in (False,True):
        for reflect in (False,True):
            def position(size,x,y):
                # Both coordinates y are measured from this tiling's seam.
                real_y = (8+y if top else 8-y) if size==9 else (7-y if top else 9+y)
                return 4*real_y+(3-x if reflect else x)
            tiles=[]
            for size in (8,9):
                for g in cap(size):
                    tiles.append(sum(1<<position(size,i%4,i//4)
                                     for i in range(4*size) if g>>i&1))
            assert all(any((g&f)==f for f in tiles) for g in ordinary(17))
            covered.update(position(9,b%4,b//4) for b in roots)
    assert covered==set(range(68)), sorted(set(range(68))-covered)
    return roots


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    name=next((arg for arg in sys.argv[1:] if arg != "--clocks"),"certificate18.json")
    clock_mode="--clocks" in sys.argv
    data=json.loads((HERE/name).read_text())
    roots=verify_data(data)
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp)
        checker=folder/"replay.exe"
        source="replay_clock.cpp" if clock_mode else "replay.cpp"
        subprocess.run(["g++","-std=c++17","-O2",str(HERE/source),"-o",str(checker)],check=True)
        def replay(item):
            key,goals=item
            target=folder/(key+".txt")
            with gzip.open(HERE/"trees"/(key+".gz"),"rb") as z:
                target.write_bytes(z.read())
            if not goals:
                assert target.stat().st_size==0
                target.unlink()
                return 0,0,0,0
            result=subprocess.run([str(checker),target.name],cwd=folder,capture_output=True,
                                  text=True,input=" ".join(map(str,goals))+"\n")
            if result.returncode:
                raise ValueError((key,result.stderr))
            lines=result.stdout.splitlines()
            k,q=0,0
            if clock_mode:
                tag,ks,qs=lines.pop(0).split()
                assert tag=="clocks"
                k,q=int(ks),int(qs)
            nums=re.fullmatch(r"\d+ local goals; (\d+) proof nodes; (\d+) branches verified\.",lines[0])
            assert nums, result.stdout
            target.unlink()
            return tuple(map(int,nums.groups()))+(k,q)
        with ThreadPoolExecutor(max_workers=4) as pool:
            counts=list(pool.map(replay,data["families"].items()))
    print(f"Nine-row one-ended roots {len(roots)}/36; independent trees {len(counts)}; "
          f"nodes {sum(row[0] for row in counts)}; branches {sum(row[1] for row in counts)}.")
    print("Seventeen-row ordinary first moves 68/68; seam geometry checked for all four tilings.")
    if len(roots)==36:
        assert check_seam(8,9)==89 and check_seam(9,9)==96
        print("Both nine-row caps use one fixed column orientation. Targets checked: 89/89 (height 17), 96/96 (height 18).")
    if clock_mode:
        lookup={key:row[2:] for key,row in zip(data["families"],counts)}
        def joint(record):
            (k1,q1),(k2,q2)=(lookup[key] for key in record["halves"])
            return max(0,k1+q2 if k1 else 0,k2+q1 if k2 else 0),q1+q2
        first={}
        for b,record in roots.items():
            if "replies" in record:
                clocks=[joint(z) for z in record["replies"].values()]
                k=2+max(c[0] for c in clocks)
                q=2+max(c[1] for c in clocks)
            else:
                k,q=joint(record)
                k+=1
                q+=1
            first[b]=(min(k,16),min(q,18))
        print("First local black cell and its (pairing, hitting) clocks:",sorted(first.items()))
        whole=(max(c[0] for c in first.values()),max(c[1] for c in first.values()))
        print("Uniform:",*whole)
        def join(a,b):
            return max(a[0]+b[1],a[1]+b[0])
        result17=[]
        for y in range(17):
            for x in range(4):
                options=[join(first[4*t+j],(9,13)) for t in (8-y,y-8)
                         if 0<=t<9 for j in (x,3-x) if 4*t+j in first]
                result17.append(min(options))
        print("Height 17, orientation chosen after first black:",max(result17))
        if len(first)==36:
            result18=[min(join(first[4*t+j],whole) for j in (x,3-x))
                      for t in range(9) for x in range(4)]
            print("Height 18, one common orientation chosen after first black:",max(result18))


if __name__=="__main__":
    main()
