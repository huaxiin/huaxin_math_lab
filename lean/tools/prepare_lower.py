"""Turn the preorder counterstrategies into ASCII random-access tables.

Only Maker moves and child offsets are written. A corrupted converter cannot
cause acceptance of an invalid move, a missing reply or an unjustified leaf.
"""
import base64
import gzip
import json
from pathlib import Path
import sys


def convert(h, depth, moves):
    data = bytearray()
    cursor = 0
    n = 4 * h
    edges = [sum(1 << (4 * (y + s*x) + x) for x in range(4))
             for s in (-1, 0, 1) for y in range(h) if 0 <= y + 3*s < h]
    edges += [sum(1 << (4*(y+j)+x) for j in range(7))
              for x in range(4) for y in range(h-6)]

    def visit(m, b, rounds):
        nonlocal cursor
        start = len(data)
        v = moves[cursor]
        cursor += 1
        if v >= n or ((m|b) >> v) & 1:
            raise ValueError("illegal move")
        m |= 1 << v
        data.append(33 + v)
        if rounds > 1 and not any(e & m == e for e in edges):
            data.extend(b'!' * (3 * n))
            for q in range(n):
                if not ((m | b) >> q) & 1:
                    off = visit(m, b | (1 << q), rounds-1)
                    if off >= 90**3:
                        raise ValueError("offset out of range")
                    pos = start+1+3*q
                    for i in range(3):
                        data[pos+i] = 33 + (off // (90**i) % 90)
        return start

    visit(0, 0, depth)
    if cursor != len(moves):
        raise ValueError("extra moves")
    return bytes(data)


if __name__ == "__main__":
    src, dest = map(Path,sys.argv[1:])
    dest.mkdir(parents=True,exist_ok=True)
    records = json.loads(gzip.decompress(src.read_bytes()))
    records = [r for r in records if r["height"] in (7, 10, 11)]
    for r in records:
        h = r["height"]
        output = convert(h,r["depth"],base64.b64decode(r["moves"]))
        (dest/f"simple{h}.txt").write_bytes(output)
