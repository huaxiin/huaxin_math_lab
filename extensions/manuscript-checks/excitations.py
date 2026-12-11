"""Rebuild the joint matching and independent local moves of a 76-row ground state."""
import json
import random
from pathlib import Path


def assign(eligible):
    owners={}
    def augment(slot,visited):
        for point in eligible[slot]:
            if point in visited:
                continue
            visited.add(point)
            if point not in owners or augment(owners[point],visited):
                owners[point]=slot
                return True
        return False
    for slot in eligible:
        augment(slot,set())
    return {slot:point for point,slot in owners.items()}


def analyze(white,pairs):
    n=76
    transverse=[tuple(4*((row+d*c)%n)+c for c in range(4))
                for row in range(n) for d in (-1,0,1)]
    vertical=[tuple(4*((row+j)%n)+c for j in range(7)) for row in range(n) for c in range(4)]
    assert len(set(white))==40 and len(pairs)==112
    occupied=set(white)
    for p in pairs:
        assert len(p)==2 and p[0]!=p[1] and occupied.isdisjoint(p)
        occupied.update(p)
    black=set(range(304))-occupied
    assert len(black)==40
    for line in transverse+vertical:
        assert len(white.intersection(line))+sum(set(p).issubset(line) for p in pairs)==1
    options={tuple(p):sorted(black.intersection(line)) for line in transverse if white.isdisjoint(line)
             for p in pairs if set(p).issubset(line)}
    return assign(options)


def main():
    white={4*((phase+6+7*j)%76)+c for c,phase in enumerate((0,17,68,9)) for j in range(10)}
    vertical=[(4*((phase-1)%76)+c,4*phase+c) for c,phase in enumerate((0,17,68,9))]
    blocked=white.union(p for pair in vertical for p in pair)
    lines=[tuple(4*((r+d*c)%76)+c for c in range(4)) for r in range(76) for d in (0,1,-1)]
    live=[line for line in lines if white.isdisjoint(line)]
    assert len(live)==108
    for seed in range(120):
        rng=random.Random(seed)
        order=list(range(108))
        rng.shuffle(order)
        opts={}
        for i in order:
            choices=[u for u in live[i] if u not in blocked]
            rng.shuffle(choices)
            for side in range(2):
                opts[i,side]=choices
        seats=assign(opts)
        if len(seats)!=216:continue
        pairs=vertical+[(seats[i,0],seats[i,1]) for i in range(108)]
        extras=analyze(white,pairs)
        if len(extras)>=24:
            print(seed,len(extras))
            Path('excitation-witness.json').write_text(json.dumps(
                dict(white=sorted(white),pairs=pairs,triples=[[*p,b] for p,b in list(extras.items())[:24]])))
            return
    raise ValueError("No witness found")


if __name__=='__main__':
    main()
