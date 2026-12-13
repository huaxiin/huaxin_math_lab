"""Check boundary costs, root-of-unity spectra and the two weighted realizations."""
from pathlib import Path
import sys

SUPPLEMENT = Path(__file__).resolve().parents[1] / 'pairing-supplement'
sys.path.insert(0, str(SUPPLEMENT / 'open'))
sys.path.insert(0, str(SUPPLEMENT / 'periodic'))
from check_upper import earliest
from check_words import periodic


# Laurent coefficients on the 76-row tail, beginning at a multiple of 76.
HEIGHTS = range(304, 380)


def check_costs(f, start, boundary, costs):
    # Four classes of (h,w) modulo (76,40), for each fixed loss.
    minima = [100] * 4
    for h in HEIGHTS:
        for w in range(f(h), f(h) + 4):
            phase = (3*w - h) % 4
            minima[phase] = min(minima[phase], 19*w - 10*h + boundary)
    assert minima == costs
    for h in range(start, start + 76):
        base = (10*h - boundary + 18) // 19
        assert f(h) == min(w for w in (base, base + 1)
                           if 19*w - 10*h + boundary >= costs[(3*w - h) % 4])
        assert f(h + 76) == f(h) + 40
    # The leading term of the numerator of the bivariate series survives.
    assert f(start + 75) != f(start - 1) + 40
    assert f(304 + 24 + 38) != f(304 + 24) + 20
    print(f'{f.__name__}: phase costs {costs}, first height {start}, dimension {start+76}')


def remainders(coefficients):
    """Return the orders of all roots of unity where the tail polynomial vanishes.

    Work over the integers. The only possible orders divide 76 = 4 * 19.
    """
    factors = {1: [-1, 1], 2: [1, 1], 4: [1, 0, 1],
               19: [1] * 19, 38: [(-1)**i for i in range(19)],
               76: [0 if i % 2 else (-1)**(i // 2) for i in range(37)]}
    zeros = set()
    for order, poly in factors.items():
        values = list(coefficients)
        for i in reversed(range(len(values) - len(poly) + 1)):
            scale = values[i + len(poly) - 1]
            for j, element in enumerate(poly):
                values[i + j] -= scale * element
        if not any(values):
            zeros.add(order)
    return zeros


def check_roots(name, values, evaluations, cancelled):
    totals = [sum(values[k::4]) for k in range(4)]
    a, b, c, d = totals
    assert (sum(values), a-b+c-d, (a-c, b-d)) == evaluations
    assert remainders(values) == cancelled
    print(f'{name}: evaluations at 1, -1, i = {evaluations}, cancelled orders {sorted(cancelled)}')


def check_progressions(name, tail, active, ordinary, marked):
    """Classify all arithmetic progressions up to rotation and coprime step.

    active[d] lists the nonconstant classes when gcd(step, 76) = d is 19
    or 38. The last two arguments list (d, residue) losing the order-2 pole.
    """
    for divisor in (1, 2, 4, 19, 38, 76):
        for residue in range(divisor):
            word = tail[residue::divisor]
            period = next(k for k in range(1, len(word) + 1)
                          if word[k:] + word[:k] == word)
            expected = len(word)
            if divisor in active and residue not in active[divisor]:
                expected = 1
            assert period == expected, (name, divisor, residue, period)
            word = word[:period]
            orders = {k for k in (2, 4, 19, 38, 76) if period % k == 0}
            # The ordinary series uses the residual word itself. In the marked
            # series each distinct residual has a separate Laurent coefficient.
            lost = remainders(word) & orders
            common = orders.copy()
            for value in set(word):
                indicator = [int(entry == value) for entry in word]
                common &= remainders(indicator)
            key = (divisor, residue)
            assert lost == ({2} if key in ordinary else set()), (name, key, lost)
            assert common == ({2} if key in marked else set()), (name, key, common)
    print(f'{name}: least shifts and both reduced denominators checked in 140 residue classes.')


def check_frame_phases(opened):
    """The degree-six leading term of A_00 occurs only for h = 5 mod 7."""
    heights = range(5, 532, 7)
    assert sorted(h % 76 for h in heights) == list(range(76))
    assert [h for h in heights if opened[h % 76] == 50] == [404]
    # Inverse of the step in Z/76; Fourier factors survive a change of origin.
    assert (7 * 11) % 76 == 1
    assert not remainders([opened[h % 76] for h in heights])
    print('Frames: 532 joint phases and the unique top-degree residual 50 verified.')


def main():
    check_costs(earliest, 99, 60, [12, 11, 10, 12])
    check_costs(periodic, 232, 0, [0, 4, 6, 8])
    opened = [10*h - 19*earliest(h) for h in HEIGHTS]
    closed = [10*h - 19*periodic(h) for h in HEIGHTS]
    gap = [periodic(h) - earliest(h) for h in HEIGHTS]
    assert opened[5::19] == [31, 50, 31, 31]
    assert closed[5::19] == [-7, -26, -7, -7]
    assert len(set(opened[8::19])) == len(set(closed[8::19])) == 1
    assert gap[7::19] == [2, 2, 3, 2]
    assert periodic(231) - earliest(231) == 4
    assert periodic(307) - earliest(307) == 3
    check_frame_phases(opened)
    check_roots('open residual', opened, (3021, 19, (0, -19)), set())
    check_roots('periodic residual', closed, (-1026, 0, (19, -19)), {2})
    check_roots('gap', gap, (213, 1, (-1, 0)), set())
    check_roots('gap 2', [int(v == 2) for v in gap], (16, 0, (2, 0)), {2})
    check_roots('gap 3', [int(v == 3) for v in gap], (59, -1, (-3, 0)), set())
    assert [i for i, v in enumerate(gap) if v == 4] == [24]

    open_active = {19: {3, 5}, 38: {3, 22, 24}}
    periodic_active = {19: {0, 5, 7, 9, 11, 13, 15, 17},
                       38: {0, 7, 9, 11, 13, 17, 24, 28, 30, 34}}
    gap_active = {d: open_active[d] | periodic_active[d] for d in open_active}
    check_progressions('open', opened, open_active,
                       {(2, 0), (19, 3)}, {(19, 3)})
    check_progressions('periodic', closed, periodic_active,
                       {(1, 0), (19, 9), (19, 11)}, {(19, 9), (19, 11)})
    gap_cancellations = {(2, 1), (19, 3), (19, 9), (19, 11)}
    check_progressions('gap', gap, gap_active, gap_cancellations, gap_cancellations)

    # Compare each height with the periodic continuation back from the tail.
    opened_exceptions = {h for h in range(7, 304) if 10*h-19*earliest(h) != opened[h % 76]}
    closed_exceptions = {h for h in range(7, 304) if 10*h-19*periodic(h) != closed[h % 76]}
    gap_exceptions = {h for h in range(7, 304) if periodic(h)-earliest(h) != gap[h % 76]}
    assert opened_exceptions == {11, 14, 20, 22, 35, 45, 56, 60, 66, 77, 98}
    assert closed_exceptions == {8, 16, 22, 29, 37, 43, 50, 58, 64, 71, 79, 92, 113, 134, 155, 231}
    assert gap_exceptions == opened_exceptions ^ closed_exceptions


if __name__ == '__main__':
    main()
