"""Reconstruct and verify the vertical/diagonal scan relaxation."""
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def diagonal_transitions():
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


def main():
    table = diagonal_transitions()
    data = "".join(" ".join(map(str, row)) + "\n" for row in table)
    cpp = Path(__file__).with_name("verify.cpp")
    with TemporaryDirectory(prefix="strip-scan-") as tmp:
        binary = Path(tmp) / "verify"
        subprocess.run(["g++", "-std=c++17", "-O3", str(cpp), "-o", str(binary)], check=True)
        result = subprocess.run([str(binary)], input=data, text=True,
                                check=True, capture_output=True)
    weights = list(map(int, result.stdout.split()))
    assert len(weights) == 56 and weights[55] == weights[28] + 55
    assert all(0 <= 27 * weight - 55 * r <= 156 for r, weight in enumerate(weights))

    def path_weight(length):
        if length < 28:
            return weights[length]
        periods, residue = divmod(length - 28, 27)
        return weights[28 + residue] + 55 * periods

    path_weights = [path_weight(r) for r in range(10001)]
    samples = {38: 19, 50: 27, 76: 42, 100: 57, 150: 88, 200: 119, 300: 181,
               500: 305, 1000: 616, 10000: 6202}
    for height, expected in samples.items():
        actual = optimized_bound(height, path_weights)
        assert actual == expected, (height, expected, actual)

    # Spot-check every residue at the beginning of the proven tail.
    base = [optimized_bound(height, path_weights) for height in range(400, 1286)]
    assert all(base[i + 443] == base[i] + 275 for i in range(443))
    print("Joint states: 263424. Edge potential verified (initial 0, maximum 156).")
    print("v_55 = v_28 + 55 on all states. Verified finite path-weight bounds.")
    print("Ten height samples and all 443 periodic tail phases checked.")


if __name__ == "__main__":
    main()
