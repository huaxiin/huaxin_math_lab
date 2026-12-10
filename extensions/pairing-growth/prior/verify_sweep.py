"""An exact difference-constraint certificate for an alternating row sweep."""

from collections import deque
from itertools import product
from math import gcd
import sys

COLUMNS = range(4)
RANK = ((0, 3, 1, 2), (2, 1, 3, 0))


def weight(y, previous, x, numerator, denominator):
    repeats = sum(any(x + sign*d == previous[-d] for d in range(1, min(len(previous), 3)+1))
                  for sign in (-1, 1))
    missing = 4 - len(set(previous + (x,))) if len(previous) == 6 else 0
    g = 3 + 4*repeats - 2*RANK[y % len(RANK)][x]
    return denominator*(36*g + 24*missing) - numerator


def check(numerator, denominator):
    states = list(product(range(len(RANK)), product(COLUMNS, repeat=6)))
    index = {s: j for j, s in enumerate(states)}
    edges = [[(index[((y+1) % len(RANK), previous[1:] + (x,))],
               weight(y, previous, x, numerator, denominator)) for x in COLUMNS]
             for y, previous in states]

    def prefix(w):
        return sum(weight(y, w[:y], x, numerator, denominator) for y, x in enumerate(w))

    starts = {index[(6 % len(RANK), w)]: prefix(w) for w in product(COLUMNS, repeat=6)}
    pot = [None]*len(states)
    for j, value in starts.items():
        pot[j] = value
    queue = deque(starts)
    queued = set(starts)
    relaxations = 0
    while queue:
        i = queue.popleft()
        queued.remove(i)
        for j, w in edges[i]:
            if pot[j] is None or pot[j] > pot[i]+w:
                pot[j] = pot[i]+w
                relaxations += 1
                if relaxations > 20_000_000:
                    raise RuntimeError("potential not found within search budget")
                if j not in queued:
                    queue.append(j)
                    queued.add(j)

    # The verifiable result uses only these inequalities, not the search algorithm.
    assert all(v is not None for v in pot)
    assert all(pot[j] <= val for j,val in starts.items())
    assert all(pot[j] <= pot[i]+w for i, ed in enumerate(edges) for j,w in ed)
    tight_edges = [[j for j,w in ed if pot[j] == pot[i]+w] for i,ed in enumerate(edges)]
    # A cycle with equality certifies sharpness of this scalar window inequality.
    colour = [0]*len(states)
    def find_cycle():
        for root in range(len(states)):
            if colour[root]:
                continue
            colour[root]=1
            stack=[(root,iter(tight_edges[root]))]
            while stack:
                i, neighbors = stack[-1]
                j = next(neighbors, None)
                if j is None:
                    stack.pop()
                    colour[i]=2
                elif not colour[j]:
                    colour[j]=1
                    stack.append((j,iter(tight_edges[j])))
                elif colour[j]==1:
                    path=[node for node,_ in stack]
                    return path[path.index(j):]
        return []
    cycle=find_cycle()
    if cycle:
        period=[states[i][1][-1] for i in cycle]
        starts_at=(states[cycle[0]][0]-1)%len(RANK)
        value=sum(weight(starts_at+k,tuple(period[(k-d)%len(period)] for d in range(6,0,-1)),
                         x,numerator,denominator) for k,x in enumerate(period))
        assert value==0
        print("tight cyclic word (first row parity, period):", starts_at, period)
    initial = [min(prefix(w) for w in product(COLUMNS, repeat=k)) for k in range(6)]
    C = -min([min(pot), *initial])
    print("states, transitions, prefixes:",len(states),sum(map(len,edges)),len(starts))
    print("short-word minima, recurrent-state range:",initial,min(pot),max(pot))
    print("weight numerator/denominator, scaled defect:",numerator,denominator,C)
    t = 5400*denominator-22*numerator
    h = 3240*denominator-10*numerator
    loss = 17712*denominator-60*numerator+12*C+2*(756*denominator+3*numerator)
    g=gcd(gcd(t,h),loss)
    print("t coefficient, h coefficient, loss (b<=2):",t//g,h//g,loss//g)
    print("asymptotic slope:",h//gcd(t,h),t//gcd(t,h))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    check(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (44,3)))
