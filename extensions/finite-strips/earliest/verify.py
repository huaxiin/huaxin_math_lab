"""Independently check a favorable history and its permanent disjoint pairs."""
from pathlib import Path
import json

def all_targets(h):
    rows = [tuple(4*y+x for x in range(4)) for y in range(h)]
    positive = [tuple(4*(y+x)+x for x in range(4)) for y in range(h-3)]
    negative = [tuple(4*(y+3-x)+x for x in range(4)) for y in range(h-3)]
    vertical = [tuple(4*(y+j)+x for j in range(7)) for x in range(4) for y in range(h-6)]
    return list(map(frozenset, rows + positive + negative + vertical))

def verify(path, height, rounds):
    witness = json.loads(path.read_text(encoding="utf-8-sig"))
    if witness["height"] != height or len(witness["black"]) != rounds:
        raise ValueError("Unexpected witness height or length")
    targets = all_targets(height)
    black, white = set(), set()
    history = list(zip(witness["black"], witness["white"], strict=True))
    vacancies = set(range(4*height))
    for b, w in history:
        vacancies.remove(b)
        black.add(b)
        if any(g <= black for g in targets):
            raise ValueError("The black move ended the game.")
        vacancies.remove(w)
        white.add(w)
    pairs = [frozenset(p) for p in witness["pairs"]]
    for pair in pairs:
        if len(pair) != 2 or not pair <= vacancies:
            raise ValueError("Invalid pair.")
        vacancies -= pair
    if vacancies:
        raise ValueError("This witness should pair all free cells.")
    remaining = [g for g in targets if not g & white]
    if any(not any(p <= g for p in pairs) for g in remaining):
        raise ValueError("Unprotected target")
    print(f"T_{height}: {len(history)} rounds, {len(pairs)} pairs, {len(targets)-len(remaining)} targets blocked, {len(remaining)} live targets paired; {len(targets)} of {len(targets)} covered.")
if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    for h, rounds in zip(range(12, 17), (4, 5, 6, 6, 6), strict=True):
        verify(root / f"witness{h}.json", h, rounds)
