"""Independent, standard-library verification of the 36 + 76k family."""

import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def check(test, message):
    if not test:
        raise ValueError(message)


def targets(y):
    yield [(x, y) for x in range(4)]
    yield [(x, y + x) for x in range(4)]
    yield [(x, y + 3 - x) for x in range(4)]
    for x in range(4):
        yield [(x, y + j) for j in range(7)]


def check_goals(label, height=None):
    checked = 0
    for y in range(76 if height is None else height):
        for x in range(4):
            v = label(x, y)
            if isinstance(v, tuple):
                dx, dy = v
                check(0 <= x + dx < 4, "column of partner")
                if height is not None:
                    check(0 <= y + dy < height, "row of partner")
                check(label(x + dx, y + dy) == (-dx, -dy), "partner does not point back")
        for g in targets(y):
            if height is not None and any(z >= height for _, z in g):
                continue
            for x, z in g:
                mark = label(x, z)
                if mark == "W":
                    break
                if isinstance(mark, tuple) and (x + mark[0], z + mark[1]) in g:
                    break
            else:
                raise ValueError(f"unprotected target {g}")
            checked += 1
    return checked


def label_table(height, whites, pairs, periodic=False):
    values = [None] * (4 * height)
    for cell in whites:
        check(0 <= cell < len(values) and values[cell] is None, "invalid white")
        values[cell] = "W"
    for (x, y), (u, v) in pairs:
        check(x in range(4) and u in range(4), "column")
        check(0 < max(abs(x - u), abs(y - v)) <= 6, "pair span")
        if not periodic:
            check(y in range(height) and v in range(height), "row")
        a, b = 4 * (y % height) + x, 4 * (v % height) + u
        check(a != b and values[a] is None and values[b] is None, "pair overlap")
        values[a], values[b] = (u - x, v - y), (x - u, y - v)
    check(values.count(None) >= values.count("W"), "too few free black cells")
    return values


def base(height, rounds):
    cert = read(f"board{height}.json")
    check(height == cert["height"], "wrong certificate")
    xy = lambda i: (i % 4, i // 4)
    pairs = [(xy(a), xy(b)) for a, b in cert["pairs"]]
    values = label_table(height, cert["white"], pairs)
    check(values.count("W") == rounds, "wrong round")
    read_label = lambda x, y: values[4*y + x]
    goals = check_goals(read_label, height)
    print(f"height {height}: {rounds} white, {len(pairs)} pairs, {goals} checked goals")
    return read_label


def solve():
    base(36, 17)
    b = base(112, 57)
    cert = json.loads((ROOT.parents[1] / "extremal" / "period76.json").read_text(encoding="utf-8"))
    check(cert["period"] == 76, "period length")
    pairs = [((x, y), (x + k*dx, y + k*dy)) for x, y, dx, dy, k in cert["pairs"]]
    labels = label_table(76, cert["white"], pairs, periodic=True)
    check(labels.count("W") == labels.count(None) == 40, "period inventory")

    def periodic(x, y):
        # Row reflection and translation align the published period with the base.
        raw = labels[4*((61 - y) % 76) + x]
        return (raw[0], -raw[1]) if isinstance(raw, tuple) else raw

    check(check_goals(periodic) == 532, "periodic target classes")
    cut = 9
    for y in range(cut - 6, cut + 6):
        for x in range(4):
            check(b(x, y) == periodic(x, y), "seam labels differ")

    # In addition to the local hypotheses of the insertion proof, replay two full extensions.
    for n in (1, 2):
        def extended(x, y):
            if y < cut:
                return b(x, y)
            if y < cut + 76*n:
                return periodic(x, y)
            return b(x, y - 76*n)

        h = 112 + 76*n
        goals = check_goals(extended, h)
        inventory = [extended(x, y) for y in range(h) for x in range(4)]
        check(inventory.count("W") == 57 + 40*n, "extended white count")
        check(inventory.count(None) >= inventory.count("W"), "extended black count")
        print(f"height {h}: {inventory.count('W')} white, {goals} checked goals")
    print("All 532 periodic target classes and both six-row seam collars verified.")


if __name__ == "__main__":
    solve()
