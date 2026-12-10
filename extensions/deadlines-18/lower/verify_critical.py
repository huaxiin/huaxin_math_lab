"""Rebuild the critical row words and rule out every compatible terminal pairing."""
import argparse
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

from ortools.sat.python import cp_model as cp


def board(height):
    goals = []
    for y in range(height):
        for x in range(4):
            for dx, dy, n in ((1, 0, 4), (1, 1, 4), (1, -1, 4), (0, 1, 7)):
                if 0 <= x+(n-1)*dx < 4 and 0 <= y+(n-1)*dy < height:
                    goals.append(tuple(4*(y+i*dy)+x+i*dx for i in range(n)))
    return goals


def columns(code):
    return [(code >> shift) & 3 for shift in (6, 4, 2, 0)]


def decode(word, order):
    k, stop, final, *history = map(int, word.split())
    assert len(history) == k
    first, prefixes = [], []
    for j, token in enumerate(history):
        w = token % 4
        cols = columns(token // 4)
        assert sorted(cols) == list(range(4))
        first.append(4*order[j]+w)
        prefixes.append([4*order[j]+x for x in cols[:cols.index(w)]])
    assert sorted(columns(final)) == list(range(4))
    prefixes.append([4*order[k]+x for x in columns(final)[:stop]])
    return set(first), prefixes, order[k]


def add_interval_bounds(model, height, alive, pairs, white, black):
    for begin in range(height):
        for end in range(begin+5, height+1):
            if begin > 3 and end < height-3:
                continue
            cells = range(4*begin, 4*end)
            edges = [g for g in alive if all(begin <= v//4 < end for v in g)]
            horizontal = sum(alive[g] for g in edges if len(g) == 4)
            vertical = []
            for x in range(4):
                targets = [g for g in edges if len(g) == 7 and g[0]%4 == x]
                if not targets:
                    continue
                need = model.new_int_var(0, (end-begin+1)//2, 'need')
                vertical.append(need)
                model.add(need <= sum(z for (a,b),z in pairs.items()
                                      if a%4 == b%4 == x and a//4 >= begin and b//4 < end))
                for residue in range(6):
                    chosen = [alive[g] for g in targets if min(g)//4%6 == residue]
                    if chosen:
                        model.add(sum(chosen) <= need)
            model.add(2*horizontal + 2*sum(vertical) + sum(white[v] for v in cells) +
                      sum(black[v] for v in cells if v in black) <= 4*(end-begin))


def test(height, rounds, order, word, seconds):
    first, prefixes, next_row = decode(word, order)
    model = cp.CpModel()
    black = {v:model.new_bool_var(f'b{v}') for row in prefixes for v in row}
    for row in prefixes:
        for a, b in zip(row, row[1:]):
            model.add(black[b] <= black[a])
    model.add(sum(black.values()) == rounds)
    white = [model.new_bool_var(f'w{i}') for i in range(4*height)]
    model.add(sum(white) == rounds)
    for v in first:
        model.add(white[v] == 1)
    for x in range(4):
        model.add(white[4*next_row+x] == 0)
    goals = [g for g in board(height) if not first.intersection(g)]
    pairs = {}
    for g in goals:
        matching = []
        for pair in combinations(sorted(g), 2):
            if pair not in pairs:
                pairs[pair] = model.new_bool_var(f'p{pair[0]}_{pair[1]}')
            matching.append(pairs[pair])
        model.add_bool_or(matching + [white[v] for v in g])
        if len(g) == 4:
            model.add_at_most_one(matching)
            for a in g:
                for z in matching:
                    model.add_at_most_one(white[a], z)
    model.add(sum(pairs.values()) <= 2*height-rounds)
    alive = {}
    for g in goals:
        z = model.new_bool_var('live')
        model.add(sum(white[a] for a in g) == 0).only_enforce_if(z)
        model.add_bool_or([white[a] for a in g]).only_enforce_if(~z)
        if len(g) == 4:
            model.add(sum(pairs[ab] for ab in combinations(sorted(g), 2)) == z)
        alive[g] = z
    add_interval_bounds(model, height, alive, pairs, white, black)
    for v in range(4*height):
        incident = [z for pair,z in pairs.items() if v in pair]
        model.add_at_most_one([white[v]] + ([black[v]] if v in black else []) + incident)
    solver = cp.CpSolver()
    solver.parameters.num_search_workers = 5
    if seconds:
        solver.parameters.max_time_in_seconds = seconds
    return solver.status_name(solver.solve(model))


def run(height, words, seconds):
    rounds, top = 10, 2
    order = list(range(height-1, height-top-1, -1)) + list(range(height-top))
    data = subprocess.check_output([str(words), str(height), str(rounds), str(top)],
                                   text=True).splitlines()
    assert len(data) == {19:14, 20:7}[height]
    for i, word in enumerate(data):
        verdict = test(height, rounds, order, word, seconds)
        print(f'h={height} word {i+1}/{len(data)} {verdict}', flush=True)
        if verdict != 'INFEASIBLE':
            raise RuntimeError('This run has not established the claimed bound.')
    print(f'd({height}) >= {rounds+1}', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--height', type=int, default=20, choices=(19,20))
    parser.add_argument('--seconds', type=int, default=0, help='optional limit per word')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory)/'critical_words.exe'
        source = Path(__file__).with_name('critical_words.cpp').resolve()
        subprocess.run(['g++','-std=c++17','-O3',str(source),'-o',str(exe)],check=True)
        run(args.height, exe, args.seconds)
