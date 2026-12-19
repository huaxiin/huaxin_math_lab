"""2007 年 4×8 辅助局的黑方策略与核验器。只用 Python 3 标准库。
短目标见 Oberwolfach Report 20/2007, p.1097 和 Csernenszky (2010), Fig.1。
以下应手表为独立构造。格子按图从左到右 A-H、从下到上 1-4。
黑只需拿满一项短目标。这里不检验黑在全平面能否先得七连。
"""
from collections import Counter
from itertools import product

xy = {(x, y): "ABCDEFGH"[x] + str(4 - y) for x, y in product(range(8), range(4))}
board = set(xy.values())
targets = []
for k in range(8):
    targets.append({v for (x, y), v in xy.items() if x == k})
    targets.append({v for (x, y), v in xy.items() if x // 4 + 2 * y == k})
for k in range(2, 10):
    targets.append({v for (x, y), v in xy.items() if x + y == k})
    targets.append({v for (x, y), v in xy.items() if 7 - x + y == k})


def check_geometry():
    """把七连按平移基 (8,0),(4,4) 分块，查是否含一整个短目标。"""
    result = Counter()
    for x0, y0 in xy:
        for dx, dy in [(1, 0), (0, 1), (1, 1), (1, -1)]:
            tiles = {}
            for j in range(7):
                x, y = x0 + dx * j, y0 + dy * j
                b, v = divmod(y, 4)
                a, u = divmod(x - 4 * b, 8)
                tiles.setdefault((a, b), set()).add(xy[u, v])
            count = sum(e <= cells for cells in tiles.values() for e in targets)
            if count == 0:
                raise ValueError(("Uncovered seven", x0, y0, dx, dy))
            result[count] += 1
    print("Seven classes by number of targets covered:", dict(result))


# 应手表仅列黑着。若白方不挡一步即胜的目标，黑下一手直接取满。
# 全局只有两处需要按白方的自由选择查表，第一次在 E2 后，第二次在 D2 后。
def after_e2(w):
    if w == "D3":
        return "G2 H3 G3 F3 H1"
    if w == "H3":
        return "F4 F2 F1"
    if w in ("F2", "G2"):
        return "F4 D3 D2"
    if w == "F1":
        return "G3 F2 E1 E3 F3 D1 D2"
    return "F1 G2"


def after_d2(first, w):
    if first in ("F2", "G2"):
        return {
            "A3": "D4 B4 C3 B2", "C3": "D4 A4 A3 B2",
            "E3": "D4 B2 A4 A3", "B2": "D4 B4 C3 C1",
            "C2": "D4 A4 A3 C1", "C1": "D4 A4 B2 A1",
        }.get(w, "C1 B2")
    if first == "F1":
        return {
            "B4": "B2 D4 A3 A1", "C3": "D4 A4 A3 B2",
            "B2": "B4 D4", "C2": "D4 B4", "C1": "D4 B4",
        }.get(w, "C3 C2")
    raise ValueError(("Unexpected D2", first, w))


def verify(black, white, line, first=None):
    """逐一检查每个合法白应，包括放任黑方下一手取胜的应法。"""
    free = board - black - white
    for m in sorted(free):
        if any(e <= black | {m} for e in targets):
            return Counter({len(black) + 1: 1})
    if not line or line[0] not in free:
        raise ValueError(("No legal move in strategy", black, white, line))
    m, *rest = line
    endings = Counter()
    for w in sorted(free - {m}):
        nxt, branch = rest, first
        if m == "E2":
            nxt, branch = after_e2(w).split(), w
        if m == "D2":
            nxt = after_d2(first, w).split()
        endings.update(verify(black | {m}, white | {w}, nxt, branch))
    if not endings:
        raise ValueError(("No win", black, white, m))
    return endings


if __name__ == "__main__":
    print("Targets by length:", dict(Counter(map(len, targets))))
    check_geometry()
    wins = verify(set(), set(), "A2 H2 C4 E2".split())
    print("Completed lines of play by Maker move number:", dict(sorted(wins.items())))
    print("Terminal histories:", sum(wins.values()))
    print("PASS. Maker wins on the auxiliary board in at most", max(wins), "moves.")
