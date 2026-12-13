"""Certify the zero-loss return series, entropy and bounded path replacements."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import log
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from orbit_factors import check_orbit_factors, columns, first_return_fraction, reachable


# Coefficients are in increasing degree. A return of length 34 + 7j has index j.
SERIES = {
    'vertical': ([1], [1, -1], 39, 40, 1),
    'positions': ([1, 7437, 5982], [1, -9786, 2352934, 914951],
                  113, 476, 1376665152767420619981801),
    'tables': ([82944, 82944 * 5252, 82944 * 5537], [1, -22680, 5126108, -1619352],
               120, 422, 13243724275602648642421159378944),
}


def check_paths(edges, anchors):
    # Longest count of upper vertical endpoints before hitting either anchor.
    # The endpoint of a walk is not counted. A finite fixed point is a proof
    # for walks of arbitrary length, including walks with repeated vertices.
    assert max(columns(x).count(7) for x in edges) == 1
    count = {x: 0 for x in edges}
    for _ in range(len(edges)):
        updated = {x: 0 if x in anchors else columns(x).count(7) + max(count[y] for y in edges[x])
                   for x in edges}
        if count == updated:
            break
        count = updated
    else:
        raise AssertionError('positive cycle away from the anchors')
    assert max(count.values()) == 4

    pure = {x for x in edges if 7 not in columns(x)}
    assert len(pure) == 832
    # Boolean matrix powers as reachable vertex sets, one bit per vertex.
    power = {x: 1 << i for i, x in enumerate(pure)}
    for length in range(1, 18):
        nxt = {}
        for x in pure:
            mask = 0
            for y in edges[x]:
                mask |= power.get(y, 0)
            nxt[x] = mask
        power = nxt
        if length == 10:
            ten = power
    assert power == ten


def check_component(edges, anchor):
    # Between the anchor and any vertex, the counts of upper endpoints along
    # paths avoiding a return must agree. A complete return uses one per column.
    potential = {anchor: (0, 0, 0, 0)}
    queue = [anchor]
    for source in queue:
        value = tuple(k + (c == 7) for k, c in zip(potential[source], columns(source)))
        for target, _ in edges[source]:
            if target == anchor:
                assert value == (1, 1, 1, 1)
            elif target in potential:
                assert value == potential[target]
            else:
                potential[target] = value
                queue.append(target)
    assert potential.keys() == edges.keys()


def output_graph(edges, anchor, kind):
    if kind == 'tables':
        return {x: [y for y, _ in row] for x, row in edges.items()}, anchor
    # Distinct output words, rather than paths carrying the same word.
    start = frozenset([anchor])
    queue = [start]
    seen = {start}
    graph = {}
    for subset in queue:
        images = defaultdict(set)
        for x in subset:
            for y, black in edges[x]:
                label = (columns(y), black if kind == 'positions' else 0)
                images[label].add(y)
        graph[subset] = []
        for targets in images.values():
            child = frozenset(targets)
            if anchor in child:
                assert child == start
            graph[subset].append(child)
            if child not in seen:
                seen.add(child)
                queue.append(child)
    return graph, start


def check_series(graph, start, kind):
    numerator, denominator = first_return_fraction(graph, start)
    expected_p, expected_q, n, arcs, first = SERIES[kind]
    assert (numerator, denominator) == (expected_p, expected_q)
    assert len(graph) == n and sum(map(len, graph.values())) == arcs
    # det(I-xA) Z(x) = adj(I-xA)_{00} for all returns Z. The first-return
    # series is 1-1/Z and has degrees <= n and <= n-1. Cross multiplication
    # with x^34 P(x^7)/Q(x^7) therefore needs only finitely many coefficients.
    bound = n + max(7 * (len(denominator) - 1), 33 + 7 * (len(numerator) - 1))
    current = {start: 1}
    counts = [0]
    for length in range(1, max(76, bound) + 1):
        nxt = Counter()
        for source, count in current.items():
            for target in graph[source]:
                nxt[target] += count
        counts.append(nxt.pop(start, 0))
        current = nxt
        value = sum(c * counts[length - 7*i] for i, c in enumerate(denominator) if 7*i <= length)
        j, rem = divmod(length - 34, 7)
        expected = numerator[j] if rem == 0 and 0 <= j < len(numerator) else 0
        assert value == expected, (kind, length, value, expected)
    assert counts[76] == first
    return numerator, denominator


def entropy(numerator, denominator):
    def evaluate(coefficients, z):
        value = sum(c * z**i for i, c in enumerate(coefficients))
        derivative = sum(i * c * z**i for i, c in enumerate(coefficients))
        return value, derivative

    # Stay on the positive interval before the first pole. Each denominator
    # is decreasing up to this explicit upper bracket, where it is positive.
    lo = Fraction(0)
    hi = Fraction(9, 10) if len(denominator) == 2 else Fraction(1, -denominator[1] + 1)
    assert evaluate(denominator, hi)[0] > 0
    assert sum(i * abs(c) * hi**(i-1) for i, c in enumerate(denominator) if i > 1) < -denominator[1]

    def sign(z):
        p, dp = evaluate(numerator, z)
        q, dq = evaluate(denominator, z)
        return dp*q - dq*p - 6*p*q

    assert sign(lo) < 0 < sign(hi)
    for _ in range(70):
        z = (lo + hi) / 2
        if sign(z) < 0:
            lo = z
        else:
            hi = z
    return log(float(evaluate(numerator, z)[0] / evaluate(denominator, z)[0] / z**6)) / 76


def main():
    with TemporaryDirectory(prefix='zero-loss-') as work:
        binary = Path(work) / 'generate'
        source = Path(__file__).with_suffix('.cpp')
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++17', source, '-o', binary],
                       check=True)
        records = subprocess.check_output([binary], text=True).splitlines()
    labeled = defaultdict(list)
    reverse = defaultdict(set)
    for row in records:
        source, target, black = map(int, row.split())
        labeled[source].append((target, black))
        reverse[target].add(source)
    edges = {x: {y for y, _ in row} for x, row in labeled.items()}
    assert len(records) == 3878 and len(edges) == 880 and edges.keys() == reverse.keys()
    patterns = [(0, 3, 5, 2), (2, 5, 3, 0)]
    anchors = {x for x in edges if columns(x) in patterns}
    assert sorted(map(columns, anchors)) == patterns
    check_paths(edges, anchors)
    fractions = {}
    for anchor in anchors:
        forward = reachable(edges, anchor)
        assert forward & anchors == {anchor}
        component = forward & reachable(reverse, anchor)
        internal = {x: [(y, b) for y, b in labeled[x] if y in component] for x in component}
        check_component(internal, anchor)
        for kind in SERIES:
            graph, root = output_graph(internal, anchor, kind)
            fractions[kind] = check_series(graph, root, kind)
    check_orbit_factors(labeled, anchors, fractions)
    print('Zero-loss graph: 880 vertices, 3878 arcs. Both anchors and all three series verified.')
    for kind, (p, q, _, _, first) in SERIES.items():
        print(f'{kind}: H=76 count {152 * first}, entropy per row {entropy(p, q):.10f}')


if __name__ == '__main__':
    main()
