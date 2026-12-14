"""Audit the published data without rerunning the large minimax searches."""
import argparse
import csv
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import sys

import axial
import braid
import braid_gap
import openings
import plane
import relay8_check
import subverify

HERE = Path(__file__).resolve().parent


def rows(name, key):
    lines = (HERE / name).read_text(encoding="utf-8-sig").splitlines()
    return [s.split()[1:] for s in lines if s.startswith(key + " ")]


def manifest():
    seen = set()
    for line in (HERE / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        expected, name = line.split("  ", 1)
        assert Path(name).name == name and name not in seen
        assert sha256((HERE / name).read_bytes()).hexdigest() == expected, name
        seen.add(name)
    print("PASS SHA-256:", len(seen), "files")


def braid_check():
    """Check the alternating 4 x 9 geometry, replies and solver transcripts."""
    braid.geometry()
    answers = [braid.response(b) for b in range(36)]
    pairs = list(enumerate(answers))
    assert all(0 <= w < 36 and w != b for b, w in pairs)
    with (HERE / "braid.csv").open(encoding="ascii", newline="") as f:
        data = list(csv.reader(f))
    assert data[0] == "black_id black_x black_y white_id white_x white_y".split()
    assert [list(map(int, row)) for row in data[1:]] == [
        [b, b%4, b//4, w, w%4, w//4] for b, w in pairs
    ]

    # Both the original search and the fixed-reply replay use flex.cpp.
    # The original includes four rejected candidates in its totals.
    profile = "9-4455-5544"
    for log, mode, expanded, calls in (
        ("wedge8a.log", "first", 27151488, 132471394),
        ("braid-replay.log", "replay", 26661621, 130153292),
    ):
        assert rows(log, "START") == [[profile, "20", "4", "95000000", mode,
                                       "34", "goals", "1", "symmetries"]]
        trials = rows(log, "TRY")
        assert all(r[2] in ("0", "1") for r in trials)
        assert len(trials) == (40 if mode == "first" else 36)
        won = [(int(b), int(w)) for b, w, result, *_ in trials if result == "1"]
        ok = [(int(b), int(w)) for key, b, w, *_ in rows(log, "OK") if key == profile]
        assert won == ok and sorted(won) == pairs
        assert [sum(int(r[i]) for r in trials) for i in (3, 4)] == [expanded, calls]
        assert rows(log, "TOTAL")[0][:4] == [profile, "36", str(expanded), str(calls)]
        assert rows(log, "TABLE") == [list(map(str, answers))]
        assert rows(log, "PASS") == [[profile]]

    log = "braid-second.log"
    assert rows(log, "START") == [["4x9", "34", "0", "36", "19", "135000000"]]
    checks = rows(log, "CHECK")
    assert [tuple(map(int, r[:3])) for r in checks] == [(b, w, 1) for b, w in pairs]
    stats = [sum(int(r[i]) for r in checks) for i in (3, 4)]
    assert stats == [49102952, 605278626]
    assert rows(log, "PASS") == [["36", *map(str, stats)]]

    build = (HERE / "braid-build.log").read_text(encoding="ascii").splitlines()
    assert [tuple(map(int, r.split()[:3])) for r in build[:-2]] == [(b, w, 1) for b, w in pairs]
    assert build[-2].split()[3].rstrip(",") == "22640959"
    assert build[-1].split()[:3] == ["DONE", "36", "1095902452"]
    assert rows("braid-raw.log", "PASS")[0][:8] == [
        "34", "goals,", "36", "openings,", "22640959", "nodes,", "311442593", "branches,"
    ]
    proof = rows("braid-cert.log", "PASS")
    assert proof[1] == "all 36 first replies match the proof".split()
    assert proof[2][:8] == [
        "34", "goals,", "36", "openings,", "8120022", "nodes,", "115972514", "branches,"
    ]
    parts = [HERE / f"braid.dat.xz.{i:03d}" for i in range(1, 5)]
    assert sum(part.stat().st_size for part in parts) == 154234048
    cases = [(str(x), k, str(b), str(w), "0") for x, k, b, w, _ in braid_gap.cases()]
    assert len(cases) == 12
    for solver in ("flex", "prove"):
        log = f"braid-gap-{solver}.log"
        lines = (HERE / log).read_text(encoding="ascii").splitlines()
        assert [tuple(r.split()[:5]) for r in lines[:-1]] == cases
        assert lines[-1] == f"PASS {solver} 12 single-gap tests"
    print("PASS (7,8,7,7): both solvers, 36 openings, 272/288 ordinary sevens")


def axial_check():
    """Test the actual four lengths, including all phase offsets and vertical gaps."""
    g = axial.inspect()
    for shift in range(10):
        uncovered = set(plane.uncovered(g, 10, shift))
        assert uncovered == {(x, y, 1) for x in range(4) for y in (1, 2, 6, 7)}
        vertical8 = {(x, y) for x, y, d in plane.uncovered(g, 10, shift, 8) if d == 1}
        assert vertical8 == {(x, y) for x in range(4) for y in (1, 6)}
    answers = axial.responses()
    profile = "10-5555d-5555d"
    log = "axis9.log"
    assert rows(log, "PASS") == [[profile]]
    assert rows(log, "TABLE") == [list(map(str, answers))]
    tried = rows(log, "TRY")
    success = {(int(b), int(w)) for b, w, result, *_ in tried if result == "1"}
    checked = {(int(b), int(w)) for key, b, w, *_ in rows(log, "OK") if key == profile}
    assert checked == success == {(b, answers[b]) for b in range(20)}
    totals = [sum(int(r[i]) for r in tried) for i in (3, 4)]
    assert totals == [434609702, 2343332848]
    assert rows(log, "TOTAL")[0][:4] == [profile, "20", *map(str, totals)]
    mirror = [4*(9-i//4) + i%4 for i in range(40)]
    assert {subverify.apply(e, mirror) for e in g} == set(g)
    with (HERE / "axial.csv").open(encoding="ascii", newline="") as f:
        records = list(csv.reader(f))[1:]
    assert len(records) == 40
    for b, raw in enumerate(records):
        w = answers[b]
        rep = (b, w) if b < 20 else (mirror[b], mirror[w])
        assert b != w and rep in checked
        assert list(map(int, raw)) == [b, b%4, b//4, w, w%4, w//4, *rep]
    print("PASS (7,9,7,7): 20 recorded wins, 40 openings, 144/160 ordinary sevens")


def tables():
    doc = (HERE / "stagger.md").read_text(encoding="utf8")
    printed = re.findall(r"^\| (\d) \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$", doc, re.M)
    assert len(printed) == 30
    for i, (name, a, b, table, count) in enumerate((
        ("p10sym.log", "4554", "4554", subverify.TEN, 10),
        ("p10w.log", "4444", "4555", subverify.MORE, 40),
        ("a154.log", "4444", "4455", subverify.BEST, 40),
    )):
        profile = f"10-{a}-{b}"
        assert rows(name, "PASS") == [[profile]]
        assert rows(name, "TABLE") == [list(map(str, table))]
        grid = sorted(printed[10*i:10*i+10])
        assert [int(k) for k, *_ in grid] == list(range(10))
        assert [int(x) for _, *row in grid for x in row] == table
        goals = plane.board(10, a, b)
        syms = list(openings.symmetries(goals, 10))
        winners = {(int(x), int(y)) for x, y, result, *_ in rows(name, "TRY") if result == "1"}
        chosen = {(int(x), int(y)) for key, x, y, *_ in rows(name, "OK") if key == profile}
        assert chosen <= winners and len(chosen) == count
        covered = {(s[x], s[y]) for s in syms for x, y in chosen}
        assert all(x != y and (x, y) in covered for x, y in enumerate(table))
        print("PASS", profile, count, "representatives cover all 40 openings")


def rectangles(name, lengths, h, ngames, nsteps):
    data = json.loads(gzip.decompress((HERE / (name + ".json.gz")).read_bytes()))
    assert tuple(data.get("lengths", [7]*4)) == lengths
    assert data["maxheight"] == h and len(data["games"]) == ngames
    cases = [(a, s, len(ids), len(proof)) for a, s, ids, proof in data["cases"]]
    assert [(a, s) for a, s, *_ in cases] == [(a, s) for a in range(1, h+1) for s in range(a//2+1)]
    assert sum(c[-1] for c in cases) == nsteps
    for solver in ("flex", "prove"):
        log = name + "-" + solver + ".log"
        assert rows(log, "ALL")[0][:3] == ["LOCAL", "LOSSES", str(ngames)]
        assert rows(log, "PASS")[0][:6] == ["all", "offsets", "at", "heights", "1", "through"]
        assert int(rows(log, "PASS")[0][6]) == h
        assert [(int(a), int(s), int(n), int(k)) for a, s, n, _, k, _ in rows(log, "CHECK")] == cases
    print("PASS", name, len(cases), "offset cases,", ngames, "games,", nsteps, "clauses")


def attacks():
    for solver in ("prove", "flex"):
        r = rows(f"gapcheck-{solver}.log", "REPLY")
        assert len(r) == 39 and {int(x) for x, outcome, *_ in r if outcome == "0"} == set(range(40)) - {28}
    r = rows("h11base.log", "TRY")
    assert len(r) == 43 and {int(w) for b, w, outcome, *_ in r if (b, outcome) == ("8", "0")} == set(range(44)) - {8}
    for log, full in (("relay8-prove.log", False), ("relay8-all-prove.log", True)):
        attacks = rows(log, "ATTACK")
        expected = set(product(relay8_check.labels(full), "de"))
        assert len(attacks) == len(expected) and {(s, m) for s, m, *_ in attacks} == expected
        wins = {(s, m, j) for s, m, j, v, *_ in rows(log, "TRY") if v == "0"}
        assert all((s, m, j) in wins for s, m, j, *_ in attacks)
    print("PASS recorded 39 and 43 replies and both relay enumerations")


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    p = argparse.ArgumentParser(description=__doc__)
    modes = p.add_mutually_exclusive_group()
    modes.add_argument("--clauses", action="store_true", help="also check the two sets of logical deductions")
    modes.add_argument("--braid", action="store_true", help="only audit the (7,8,7,7) geometry and records")
    modes.add_argument("--axial", action="store_true", help="only audit the (7,9,7,7) geometry and reply data")
    args = p.parse_args()
    manifest()
    if not args.axial:
        braid_check()
    if args.braid:
        print("No minimax or proof replay was run. See braid.md for both procedures.")
        return
    axial_check()
    if args.axial:
        print("No minimax search was rerun. See axial.md for both full replay commands.")
        return
    tables()
    attacks()
    rectangles("rect12", (7, 7, 7, 7), 12, 7960, 14639)
    rectangles("r8h10", (7, 8, 7, 7), 10, 5953, 11220)
    for script in (["plane.py", "--all", "--geometry"], ["period.py"], ["vector_check.py"]):
        subprocess.run([sys.executable, "-B", *script], cwd=HERE, check=True)
    if args.clauses:
        for name in ("rect12", "r8h10"):
            subprocess.run([sys.executable, "-B", "rectcheck.py", name+".json.gz", "clauses"],
                           cwd=HERE, check=True)
    print("PASS selected checks. No minimax search was rerun. See solver.md and rectangles.md.")


if __name__ == "__main__":
    main()
