"""Derive first returns and certify all zero-loss orbit factors from the row graph.

Called by ground_states.py. All polynomial coefficients are in ascending order.
The row weight is x times u to the power (white count minus black count).
"""
from collections import Counter, defaultdict
from itertools import zip_longest


# After removing both anchors, a recurrent component has one vertical phase
# pattern, identified by the four digits on the row where column zero is white.
# The two numbers after the pattern are the component and relation monoid sizes.
PHASES = {
    '6304': (61, 118), '6251': (61, 118),
    '6405': (73, 52), '6150': (73, 30),
    '6420': (74, 59), '6135': (74, 59),
    '6205': (75, 6), '6130': (75, 6), '6425': (75, 6), '6350': (75, 6),
}

# Published polynomials for the factor 1/D (tables) or B/A (positions).
# The 61-vertex factors D and A will be compared with the two return denominators.
TABLE_D = {
    73: [1, -1854, 54360, 578070, -558657],
    74: [1, -18792, 3594176, 213863640, -802686900],
    75: [1, -13452, 3018411],
}
POSITION_A = {
    73: [1, -254, 1293, 126],
    74: [1, -9742, 2359667, 74940227, 1839685524, -779966820],
    75: [1, -5235, 1266480],
}
POSITION_B = {
    61: [1, -3326, -13311],
    73: [1, -64, -32],
    74: [1, -3300, -391260, -16990416, 461090664, -1492992],
    75: [1, -1983],
}


def columns(state):
    return tuple((state >> (12 + 3 * c)) & 7 for c in range(4))


def reachable(edges, start):
    seen = {start}
    queue = [start]
    for source in queue:
        for target in edges[source]:
            if target not in seen:
                seen.add(target)
                queue.append(target)
    return seen


def cyclic_components(labeled, omit=()):
    remaining = labeled.keys() - set(omit)
    edges = {x: {y for y, _ in labeled[x] if y in remaining} for x in remaining}
    reverse = defaultdict(set)
    for x, targets in edges.items():
        for y in targets:
            reverse[y].add(x)
    while remaining:
        root = next(iter(remaining))
        component = reachable(edges, root) & reachable(reverse, root)
        remaining.difference_update(component)
        if len(component) > 1 or root in edges[root]:
            yield component


def multiply(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def subtract(p, q):
    return [a - b for a, b in zip_longest(p, q, fillvalue=0)]


def determinant(rows):
    """det(I-xA) from the first n traces, restricted to vertices present as keys."""
    index = {x: i for i, x in enumerate(rows)}
    n = len(index)
    outgoing = [[(index[y], w) for y, w in row.items() if y in index] for row in rows.values()]
    traces = [0] * (n + 1)
    for start in range(n):
        current = [0] * n
        current[start] = 1
        for step in range(1, n + 1):
            nxt = [0] * n
            for i, count in enumerate(current):
                if count:
                    for target, weight in outgoing[i]:
                        nxt[target] += count * weight
            traces[step] += nxt[start]
            current = nxt
    coefficients = [1]
    for k in range(1, n + 1):
        total = sum(c * traces[k - i] for i, c in enumerate(coefficients))
        assert total % k == 0
        coefficients.append(-total // k)
    while coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def first_return_fraction(graph, anchor):
    """Compute x^34 P(x^7)/Q(x^7) by deleting the anchor. No fitted coefficients."""
    rows = {x: Counter(targets) for x, targets in graph.items()}
    full = determinant(rows)
    del rows[anchor]
    denominator = determinant(rows)
    numerator = subtract(denominator, full)
    assert all(i % 7 == 0 or c == 0 for i, c in enumerate(denominator))
    assert all((i >= 34 and (i - 34) % 7 == 0) or c == 0 for i, c in enumerate(numerator))
    return numerator[34::7], denominator[::7]


def charge_potential(state):
    digits = columns(state)
    phi = sum(i if i <= 5 else -1 for i in digits)
    diagonal = sum(min((state >> (2 * i)) & 3, 2) for i in range(6))
    return 7 * (digits.count(7) + diagonal) - 4 * phi


def seven_row_data(labeled, component, layer):
    """Count paths with multiplicity, and distinct black words with their relations."""
    matrix = {}
    for start in layer:
        current = {start: 1}
        for _ in range(7):
            nxt = Counter()
            for x, count in current.items():
                for y, _ in labeled[x]:
                    if y in component:
                        nxt[y] += count
            current = nxt
        assert current.keys() <= set(layer)
        matrix[start] = current

    # For a given word and destination, one bit per possible source.
    paths = {(): {x: 1 << i for i, x in enumerate(layer)}}
    for _ in range(7):
        extended = defaultdict(lambda: defaultdict(int))
        for word, sources in paths.items():
            for x, mask in sources.items():
                for y, black in labeled[x]:
                    if y in component:
                        extended[word + (black,)][y] |= mask
        paths = extended
    words = Counter(tuple(sources.get(x, 0) for x in layer) for sources in paths.values())
    return determinant(matrix), words


def compose(left, right):
    """The relation for a word read first through left, then through right."""
    result = []
    for mask in right:
        sources = 0
        while mask:
            bit = mask & -mask
            mask ^= bit
            sources |= left[bit.bit_length() - 1]
        result.append(sources)
    return tuple(result)


def check_position_factor(words, width, size, a, b):
    identity = tuple(1 << i for i in range(width))
    queue = [identity]
    seen = {identity}
    accepted = set()
    edges = {}
    for relation in queue:
        if any(mask & (1 << i) for i, mask in enumerate(relation)):
            accepted.add(relation)
        else:
            # A word cannot acquire a periodic witness only after repetition.
            power = relation
            for _ in range(width - 1):
                power = compose(power, relation)
            assert not any(power)
        edges[relation] = Counter()
        for label, multiplicity in words.items():
            child = compose(relation, label)
            edges[relation][child] += multiplicity
            if child not in seen:
                seen.add(child)
                queue.append(child)
    assert len(queue) == size

    # Compare the accepting counts with z (B'/B - A'/A). The generating
    # function for nonempty accepted words has both degrees at most size.
    denominator = multiply(a, b)
    da = [i * c for i, c in enumerate(a)]
    db = [i * c for i, c in enumerate(b)]
    numerator = subtract(multiply(a, db), multiply(da, b))
    current = {identity: 1}
    counts = [0]
    for n in range(1, size + len(denominator)):
        nxt = Counter()
        for source, count in current.items():
            for target, weight in edges[source].items():
                nxt[target] += count * weight
        current = nxt
        counts.append(sum(current[t] for t in accepted))
        expected = numerator[n] if n < len(numerator) else 0
        assert sum(c * counts[n - i] for i, c in enumerate(denominator[:n+1])) == expected


def seven_step(poly):
    expanded = [0] * (7 * (len(poly) - 1) + 1)
    expanded[::7] = poly
    return expanded


def check_orbit_factors(labeled, anchors, fractions):
    # Telescoping gives 7Q = 38V - 2H on every closed walk.
    for x, row in labeled.items():
        for y, black in row:
            charge = columns(x).count(6) - black.bit_count()
            loss = 7 * charge + 2 - 38 * columns(x).count(7)
            assert loss == charge_potential(y) - charge_potential(x)

    p, q = fractions['tables']
    table_d = {61: q, **TABLE_D}
    position_a = {61: fractions['positions'][1], **POSITION_A}
    phases = set()
    for component in cyclic_components(labeled, anchors):
        assert all(7 not in columns(x) for x in component)
        phase, = {columns(x) for x in component if columns(x)[0] == 6}
        name = ''.join(map(str, phase))
        assert name not in phases
        phases.add(name)
        size, monoid_size = PHASES[name]
        assert len(component) == size
        layers = [sorted(x for x in component if columns(x)[0] == i) for i in range(7)]
        layer = min(layers, key=len)
        assert len(layer) == {61: 6, 73: 4, 74: 4, 75: 2}[size]
        d, words = seven_row_data(labeled, component, layer)
        assert d == table_d[size]
        check_position_factor(words, len(layer), monoid_size, position_a[size], POSITION_B[size])
    assert phases == PHASES.keys()

    # Independent check at u=1. Compute the unsplit full graph determinant
    # on its recurrent components and compare with the assembled polynomial.
    graph = {x: Counter(y for y, _ in row) for x, row in labeled.items()}
    actual = [1]
    for component in cyclic_components(labeled):
        actual = multiply(actual, determinant({x: graph[x] for x in component}))
    half = subtract(seven_step(q), [0] * 34 + seven_step(p))
    for size in (73, 74, 75, 75):
        half = multiply(half, seven_step(table_d[size]))
    assert len(actual) == 265 and actual == multiply(half, half)
    print('All ten pure phases and three orbit products verified. Table determinant degree 264.')
