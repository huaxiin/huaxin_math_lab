"""Reconstruct and verify the vertical/diagonal scan relaxation."""
from itertools import product
from math import prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from schedules import verify_schedules


def diagonal_transitions():
    # k counts an initial run of black cells or reserved vertical endpoints.
    alphabet = [(k, w) for k in range(4) for w in range(2) if k < 3 or w == 1]
    suffixes = [word for length in range(4) for word in product(alphabet, repeat=length)]
    indices = {word: i for i, word in enumerate(suffixes)}

    def allowed(word):
        if len(word) < 4:
            return True
        (a, first_white), (b, _), (c, _), (d, last_white) = word
        forward = a >= 1 and b >= 2 and c == 3 and not last_white
        backward = not first_white and b == 3 and c >= 2 and d >= 1
        return not (forward or backward)

    table = [
        tuple(indices[(suffix + (letter,))[-3:]] if allowed(suffix + (letter,)) else -1
              for letter in alphabet)
        for suffix in suffixes
    ]
    classes = [0] * len(table)
    while True:
        images = {}
        refined = []
        for row in table:
            signature = tuple(classes[i] if i >= 0 else -1 for i in row)
            refined.append(images.setdefault(signature, len(images)))
        if refined == classes:
            assert len(images) == 12
            assert classes[indices[()]] == 0
            return list(images)
        classes = refined


def ceil_div(n, d):
    return -(-n // d)


def suffix_white_bound(rows, black):
    weighted = ceil_div(10 * rows - 60 + 3 * black, 22)
    upper = (rows - 1) // 6
    if upper < 1:
        return max(0, weighted)
    # The objective in j increases up to rows/7 and then decreases.
    candidates = [min(upper, max(1, j)) for j in (rows // 7, ceil_div(rows, 7))]
    transverse = max(
        ceil_div(2 * (rows - 6 + 4 * j - max(0, 7 * j - rows)) + black, 7)
        for j in candidates
    )
    return max(0, weighted, transverse)


def optimized_bound(height, path_weight):
    values = []
    for rows in range(height + 1):
        suffix = height - rows
        for black in range(min(2, 4 * suffix) + 1):
            white = rows + suffix_white_bound(suffix, black)
            values.append(max(black, white, 2 * white - black - path_weight[rows]))
    return min(values)


def verify_denominators(bounds):
    """Check both reduced generating functions on one proven period of L."""
    residuals = [5 * h - 8 * bounds[h] for h in range(186, 282)]
    # The coefficient of v^51 is the single monomial z^(-5) in Laurent
    # coordinates z = x^8 y^5, v = x^5 y^3. It is coprime to 1 - z^12.
    assert [186 + i for i, c in enumerate(residuals) if c == 51] == [215]
    assert 5 * bounds[215] - 3 * 215 == -5

    # Over F_769 the 96th roots of unity are exactly the powers of 16.
    # The product of R at all these roots is Res(X^96 - 1, R) modulo 769.
    roots = {pow(16, i, 769) for i in range(96)}
    assert len(roots) == 96 and pow(16, 96, 769) == 1
    values = [sum(c * pow(root, i, 769) for i, c in enumerate(residuals)) % 769
              for root in roots]
    assert prod(values) % 769 == 299


def main():
    if not __debug__:
        raise RuntimeError("Run the verifier without Python optimization to enable assertions")
    table = diagonal_transitions()
    data = "".join(" ".join(map(str, row)) + "\n" for row in table)
    cpp = Path(__file__).with_name("verify.cpp")
    with TemporaryDirectory(prefix="strip-scan-") as tmp:
        binary = Path(tmp) / "verify"
        subprocess.run(["g++", "-std=c++17", "-O3", str(cpp), "-o", str(binary)], check=True)
        result = subprocess.run([str(binary)], input=data, text=True,
                                check=True, capture_output=True)
    weights = list(map(int, result.stdout.split()))
    assert len(weights) == 37 and weights[36] == weights[30] + 12
    assert all(0 <= weight - 2 * r <= 6 for r, weight in enumerate(weights))

    def path_weight(length):
        if length < 30:
            return weights[length]
        periods, residue = divmod(length - 30, 6)
        return weights[30 + residue] + 12 * periods

    path_weights = [path_weight(r) for r in range(10001)]
    samples = {38: 19, 50: 27, 76: 42, 100: 58, 150: 88, 200: 120, 300: 182,
               500: 307, 1000: 619, 10000: 6245}
    for height, expected in samples.items():
        actual = optimized_bound(height, path_weights)
        assert actual == expected, (height, expected, actual)

    # The paper proves the shift for h >= 400. Check all earlier shifts down to
    # 186 as well as one full period of the proven tail and both maximal proper
    # divisors of 96. The latter exclude a shorter period for 8 L(h) - 5 h.
    bounds = {h: optimized_bound(h, path_weights) for h in range(185, 592)}
    assert all(bounds[h + 96] == bounds[h] + 60 for h in range(186, 496))
    assert (bounds[185], bounds[281]) == (111, 170)
    assert (bounds[401], bounds[433], bounds[449]) == (245, 266, 276)
    verify_denominators(bounds)
    verify_schedules()
    print("Joint states: 263424. Edge potential verified (initial 0, maximum 6).")
    print("v_36 = v_30 + 12 on all states. Verified finite path-weight bounds.")
    print("Ten height samples verified. Least affine period 96, increment 60, from h = 186.")
    print("Reduced denominators verified for the ordinary and bivariate series of L.")
    print("Sweep chronology verified for heights 1–4 and both periodic placements checked.")


if __name__ == "__main__":
    main()
