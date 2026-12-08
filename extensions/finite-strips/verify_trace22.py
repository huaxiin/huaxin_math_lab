"""Verify a 22-round path against the actual cap certificate and ordinary targets.

Usage: python -B verify_trace22.py [cap8_9_14.txt.gz] [trace22.json] [short_roots.txt]
Only the standard library is needed. All cell indices are 4*y+x.
"""
from array import array
import gzip
from itertools import combinations
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryFile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cells(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def ordinary(h):
    return [sum(1 << (4*(y+i*dy)+x+i*dx) for i in range(k))
            for y in range(h) for x in range(4)
            for dx,dy,k in ((1,0,4),(1,1,4),(1,-1,4),(0,1,7))
            if 0 <= x+(k-1)*dx < 4 and 0 <= y+(k-1)*dy < h]


def cap():
    extra = [[(x,i) for i in range(4)] for x in range(4)]
    extra += [[(2,0),(1,1),(0,2)],[(1,0),(2,1),(3,2)],[(1,0),(0,1)]]
    return ordinary(8) + [sum(1 << (4*(7-t)+x) for x,t in g) for g in extra]


def simplify(raw):
    goals = []
    for edge in sorted(set(raw), key=lambda e:(e.bit_count(),e)):
        if all((e&edge) != e for e in goals):
            goals.append(edge)
    reserved = []
    while True:
        used = repeated = 0
        for e in goals:
            repeated |= used & e
            used |= e
        keep = []
        for e in goals:
            private = e & ~repeated
            if private.bit_count() >= 2 and (e.bit_count() <= 3 or private == e):
                endpoints = iter(cells(private))
                reserved.append((1 << next(endpoints)) | (1 << next(endpoints)))
            else:
                keep.append(e)
        if len(keep) == len(goals):
            return keep, reserved
        goals = keep


def leaf_pairs(goals):
    """The certificate verifier's deterministic ascending augmenting paths."""
    owner = {}
    def assign(slot, visited):
        for v in cells(goals[slot//2]):
            if v in visited:
                continue
            visited.add(v)
            if v not in owner or assign(owner[v], visited):
                owner[v] = slot
                return True
        return False
    for slot in range(2*len(goals)):
        if not assign(slot, set()):
            return None
    pairs = [0]*len(goals)
    for v,i in owner.items():
        pairs[i//2] |= 1 << v
    return pairs


def cap_trace(moves, offsets, tree, finish):
    raw = cap()
    goals, reserved = simplify(raw)
    node = len(offsets)-1
    black = white = 0
    tags = []
    for turn,(b,w) in enumerate(moves,1):
        require(0 <= b < 32 and 0 <= w < 32 and b != w, "invalid cells")
        mb,wb = 1<<b,1<<w
        require(not ((black|white)&(mb|wb)), "reused cap square")
        require(any(not g&white for g in raw), "cap should already transfer the move")
        black |= mb
        require(all(g&black != g for g in raw), "immediate Black win")
        pending = next((p for p in reserved if p&mb), None)
        if pending is not None:
            require(wb == pending ^ mb, "wrong private pair response")
            reserved.remove(pending)
            tags.append("pair")
        else:
            require(node > 0, "unaccounted inactive Black move")
            active = 0
            for g in goals:
                active |= g
            require(active&mb, "trace has an inactive unreserved move")
            tree.seek(offsets[node])
            label,*entries = tree.readline().split()
            require(int(label)==node and len(entries)==active.bit_count(), "branch list")
            i = (active & (mb-1)).bit_count()
            response,child = map(int,entries[i].split(b":"))
            require(response==w and 0<=child<node, "wrong tree response")
            tags.append(str(node))
            node = child
            goals, new = simplify([g&~mb for g in goals if not (g&wb)])
            reserved.extend(new)
            if node == 0:
                pairs = leaf_pairs(goals)
                require(pairs is not None, "path needs a different terminal matching")
                reserved.extend(pairs)
                goals = []
        white |= wb
    if finish:
        require(all(g&white for g in raw), "first cap not finished after round 14")
    return tags


def check_global(data):
    goals = ordinary(16)
    require(len(goals)==82, "ordinary board")
    flip = lambda p:4*(15-p//4)+p%4
    upper = [[flip(b),flip(w)] for b,w in data["upper_local"]]
    lower = data["lower_local"]
    mixed = data.get("interleave_first", False)
    moves = (upper[:1]+lower[:1]+upper[1:]+lower[1:]) if mixed else upper+lower
    require(len(upper)==14 and len(moves)==22,"trace lengths")
    checks = data["obstructions_14_to_22"]
    require(len(checks)==9, "prefix witness count")
    black = white = 0
    for turn,(b,w) in enumerate(moves,1):
        mb,wb = 1<<b,1<<w
        require(mb!=wb and not ((mb|wb)&(black|white)), "illegal full-board move")
        black |= mb
        require(all(g&black!=g for g in goals),"completed ordinary target")
        white |= wb
        if turn < 14:
            low = (1<<32)-1
            black_count=(black&low).bit_count()
            white_count=(white&low).bit_count()
            require(black_count==white_count and white_count<=1, "lower cap advanced twice")
            # A White stone hits at most four of the 22 pairwise-linear lower
            # targets enumerated below. Covering the others needs too many cells.
            require(2*(22-4*white_count) > 32-black_count-white_count,
                    "early lower-cap obstruction")
            continue
        family = [goals[i] for i in checks[turn-14]]
        require(all(not g&white for g in family), "line already blocked")
        empty = [g&~black for g in family]
        require(all((e&f).bit_count()<=1 for e,f in combinations(empty,2)),
                "two targets might share a pair")
        population = 0
        for e in empty:
            population |= e
        require(population.bit_count()<2*len(family),"no counting obstruction")
        print(f"Round {turn}: {len(family)} live targets need {2*len(family)}"
              f" distinct cells, but use only {population.bit_count()}.")
    print("Final residuals:", [list(cells(e)) for e in empty])
    # The 8 rows, 10 full diagonals and one vertical seven per column give
    # 22 targets with pairwise intersections of size at most one.
    untouched = [g for g in ordinary(8) if g.bit_count()==4]
    untouched += [sum(1<<(4*y+x) for y in range(7)) for x in range(4)]
    require(len(untouched)==22 and all((g&f).bit_count()<=1
                for g,f in combinations(untouched,2)) and
            all(sum(bool(g&(1<<v)) for g in untouched)<=4 for v in range(32)),
            "early low-cap obstruction")


def main():
    here=Path(__file__).resolve().parent
    certificate = Path(sys.argv[1]) if len(sys.argv)>1 else here/"cap8_9_14.txt.gz"
    witness = Path(sys.argv[2]) if len(sys.argv)>2 else here/"trace22.json"
    data=json.loads(witness.read_text(encoding="utf-8"))
    with TemporaryFile("w+b") as tree:
        with gzip.open(certificate,"rb") as src:
            shutil.copyfileobj(src,tree)
        tree.seek(0)
        offsets = array("I",[0])
        position=0
        for line in tree:
            offsets.append(position)
            position+=len(line)
        require(len(offsets)-1==909169,"wrong cap tree")
        for key,finish in [("upper_local",True),("lower_local",False)]:
            print(key, " ".join(cap_trace(data[key],offsets,tree,finish)))
    check_global(data)
    if len(sys.argv)>3 and data.get("interleave_first",False):
        # With opposite-cap first and second Black moves, the global two-move
        # rule can only use a short first contact in the common orientation.
        roots = {int(row.split()[0]) for row in
                 Path(sys.argv[3]).read_text(encoding="ascii").splitlines()}
        first, white = data["upper_local"][0]
        second, _ = data["lower_local"][0]
        reflected = 4*(first//4)+3-first%4
        require(len(roots)==12 and first not in roots and reflected not in roots
                and white==29 and second not in roots, "opening uses a short branch")
        print("Global first-two-move rule uses the unreflected general fallback.")
    print("No global protective pairing at any completed round from 0 through 22.")


if __name__=="__main__":
    main()
