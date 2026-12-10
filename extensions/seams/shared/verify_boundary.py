"""Compare gluing with a direct matching search on the archived height-16 positions."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
from boundary import bits, clean_seam_obstruction, glue_at_cut, minimal, pairing, pair_on_tile, union
from check_glue import all_global_matchings, check_match, targets


def small_tests():
    def families(mask):
        subs = [i for i in range(1,mask+1) if i & mask == i]
        return [tuple(v for j,v in enumerate(subs) if i >> j & 1)
                for i in range(1 << len(subs))]
    both = [1<<0, 1<<4]
    a,b=1<<1,1<<2
    matchings = list(all_global_matchings([*both,a,b]))
    checks = 0
    for l,r in product(families(union(both)|a),families(union(both)|b)):
        gs=l+r
        direct = any(all(any(g & p == p for p in m) for g in gs) for m in matchings)
        out = glue_at_cut(l,r)
        assert (out is not None) == direct
        check_match(gs,out,union([*both,a,b]))
        checks += 1
    return checks


def archived_prefixes():
    directory = Path(__file__).resolve().parents[2] / "finite-strips"
    for name in ("trace22.json", "trace22-short.json", "trace22-online.json"):
        data = json.loads((directory / name).read_text(encoding="utf-8"))
        def reflect(cell):
            return 4*(15-cell//4) + cell%4
        upper = [(reflect(b), reflect(w)) for b,w in data["upper_local"]]
        lower = data["lower_local"]
        if data.get("interleave_first"):
            moves = upper[:1]+lower[:1]+upper[1:]+lower[1:]
        else:
            moves = upper+lower
        assert len(moves)==22 and len({c for r in moves for c in r})==44
        assert all(0<=c<64 for r in moves for c in r)
        for turn in (17,20,21):
            yield moves[:turn]


def main():
    goals = list(targets(16))
    totals=Counter()
    for history in archived_prefixes():
        black=sum(1<<b for b,w in history)
        white=sum(1<<w for b,w in history)
        vacant=(1<<64)-1-black-white
        # Fix a geometrically balanced cut for this entire prefix before
        # seeing the next two moves. Each target belongs to one side.
        live=[(c,g) for c,g in goals if not g&white]
        def balance(s):
            n=sum(c<2*s for c,g in live)
            return abs(2*n-len(live)),abs(s-8),s
        cut=min(range(1,16),key=balance)
        input_left=tuple(g for c,g in live if c<2*cut)
        input_right=tuple(g for c,g in live if c>=2*cut)
        for b in bits(vacant):
            assert not any(g & (black|b) == g for _,g in goals)
            for w in bits(vacant^b):
                l=tuple(g&~(black|b) for g in input_left if not g&w)
                r=tuple(g&~(black|b) for g in input_right if not g&w)
                ports=union(l)&union(r)
                stats={}
                out=pair_on_tile(16,cut,black|b,white|w,stats)
                baseline={}
                unpeeled=glue_at_cut(l,r,baseline,simplify=False)
                reference=pairing(minimal(l+r))
                assert (out is not None)==(reference is not None)
                if clean_seam_obstruction(16,cut,white|w):
                    assert out is None
                assert (unpeeled is not None)==(out is not None)
                check_match(l+r,out,vacant^b^w)
                check_match(l+r,unpeeled,vacant^b^w)
                totals["positions"]+=1
                totals["with_pairing"]+=int(out is not None)
                totals["ports_gt_two"]+=int(ports.bit_count()>2)
                totals["first_try"]+=int(stats["nodes"]==1)
                totals["max_ports"]=max(totals["max_ports"],ports.bit_count())
                totals["max_nodes"]=max(totals["max_nodes"],stats["nodes"])
                totals["search_nodes"]+=stats["nodes"]
                totals["common_branches"]+=stats["common_branches"]
                totals["unpeeled_nodes"]+=baseline["nodes"]
                totals["unpeeled_max"]=max(totals["unpeeled_max"],baseline["nodes"])
                totals["unpeeled_first"]+=int(baseline["nodes"]==1)
    assert totals["positions"]==5652
    print(dict(totals))
    print("Direct full-matching enumeration on small two-port games:",small_tests())

    # A legal position attaining the global bound of three shared pairs.
    rows=["BBBW"]*3+["...W"]*2+["BBBW"]*3+["WWWW"]*2+["WW.."]
    black=sum(1<<i for i,c in enumerate("".join(rows)) if c=="B")
    white=sum(1<<i for i,c in enumerate("".join(rows)) if c=="W")
    assert black.bit_count()==white.bit_count()==18
    live=[(c,g&~black) for c,g in targets(len(rows)) if not g&white]
    assert all(g for _,g in live)
    expected=sorted((1<<(12+x))|(1<<(16+x)) for x in range(3))
    for half in [tuple(g for c,g in live if c<8),tuple(g for c,g in live if c>=8)]:
        assert sorted(half)==expected
    assert sorted(glue_at_cut([g for c,g in live if c<8],[g for c,g in live if c>=8]))==expected
    assert sorted(pair_on_tile(len(rows),4,black,white))==expected
    assert pair_on_tile(16,8,0,0) is None
    print("Sharp three-column example: all three vertical pairs are forced on both sides.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Please run without -O.")
    main()
