"""Check the branch-value and denominator certificates for zero-loss orbits.

The rational first-return series come from ground_states.py. Polynomial
coefficients are stored in ascending degree and arithmetic is modulo 13.
"""
from math import comb

from ground_states import SERIES


PRIME = 13
# Coefficients of Res_z(z^6 Q - X P, 6 P Q + z (P Q' - P' Q)).
BRANCH_VALUES = {
    'vertical': [12, 7],
    'positions': [12, 9, 5, 9, 3, 8],
    'tables': [4, 9, 2, 4, 1, 9],
}


def derivative(poly):
    return [i * poly[i] % PRIME for i in range(1, len(poly))]


def resultant(f, g):
    """Compute Res(f,g) by reducing f modulo g after swapping the arguments."""
    if not g:
        return 0
    m, n = len(f) - 1, len(g) - 1
    if n == 0:
        return pow(g[0], m, PRIME)
    remainder = f.copy()
    inverse = pow(g[-1], -1, PRIME)
    while len(remainder) >= len(g):
        offset = len(remainder) - len(g)
        factor = remainder[-1] * inverse % PRIME
        for i, c in enumerate(g):
            remainder[offset + i] = (remainder[offset + i] - factor * c) % PRIME
        while remainder and not remainder[-1]:
            remainder.pop()
    if not remainder:
        return 0
    # At a root of g, f agrees with its remainder. Compensate for the drop
    # in the degree of f with the corresponding power of g's leading term.
    scale = (-1)**(m * n) * pow(g[-1], len(f) - len(remainder), PRIME)
    return scale * resultant(g, remainder) % PRIME


def square_free(poly):
    return len(poly) == 1 or resultant(poly, derivative(poly)) != 0


def check_branch_values(p, q, expected):
    # Away from zero and poles, the derivative of z^6 Q/P vanishes at T = 0.
    # Each pair of monomials contributes (6 + j - i) p_i q_j to T_{i+j}.
    critical = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            critical[i + j] += (6 + j - i) * a * b
    critical = [c % PRIME for c in critical]
    assert critical[-1] and len(critical) == len(expected) <= PRIME
    assert expected[0] and expected[-1] and square_free(expected)

    # The resultant has degree at most deg T in X. Its values at deg T + 1
    # distinct points certify the complete polynomial in the manuscript.
    for x in range(len(critical)):
        kernel = [0] * 6 + q
        for i, a in enumerate(p):
            kernel[i] = -x * a % PRIME
        value = sum(c * x**i for i, c in enumerate(expected)) % PRIME
        assert resultant(kernel, critical) == value


def check_return_denominator(p, q):
    # At t = 1 the anchored return denominator is Q(x^7) - x^34 P(x^7).
    denominator = [0] * (35 + 7 * (len(p) - 1))
    for i, c in enumerate(q):
        denominator[7 * i] = c
    for i, c in enumerate(p):
        denominator[34 + 7 * i] = -c % PRIME
    assert square_free(denominator)


def main():
    if not __debug__:
        raise RuntimeError('Run the verifier without Python optimization to enable assertions')
    assert SERIES.keys() == BRANCH_VALUES.keys()
    for name, (numerator, denominator, *_) in SERIES.items():
        p = [c % PRIME for c in numerator]
        q = [c % PRIME for c in denominator]
        assert p[0] and p[-1] and q[-1] and denominator[0] == 1
        assert len(q) - len(p) == 1 and len(q) in (2, 4)
        assert resultant(p, q) and square_free(p) and square_free(q)
        check_return_denominator(p, q)
        check_branch_values(p, q, BRANCH_VALUES[name])
        degree = comb(6 + len(q) - 1, len(q) - 1)
        print(f'{name}: branch values verified modulo {PRIME}, predicted degree {degree}.')


if __name__ == '__main__':
    main()
