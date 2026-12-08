"""Add explicit pair witnesses and random-access offsets to preorder trees.

This converter is untrusted. Lean checks every legal move and the full
pairing condition on the original targets on the actual reflected boards.
Input: a directory with subdirectories h7,...,h11 containing *.bin.
Output: one printable ASCII certificate per height.
"""
from functools import lru_cache
from pathlib import Path
import sys


def prepare(height, source, dest):
    n = 4 * height
    board = (1 << n) - 1
    bits = [1 << p for p in range(n)]
    across = [sum(bits[4*(y+s*x)+x] for x in range(4))
              for s in (-1,0,1) for y in range(height) if 0<=y+3*s<height]
    vertical = [[sum(bits[4*(y+t)+x] for t in range(7))
                 for y in range(height-6)] for x in range(4)]
    data = bytearray(7*n)
    history = 0

    def pointer(k):
        if k >= 1 << 30:
            raise ValueError("pointer overflow")
        return bytes(33 + ((k>>(6*j))&63) for j in range(5))

    @lru_cache(maxsize=1024)
    def live(b):
        demands = [e for e in across if not e&b]
        for col in vertical:
            common = board
            for e in col:
                if not e&b:
                    common &= e
            if common != board:
                demands.append(common)
        return tuple(demands)

    @lru_cache(maxsize=2048)
    def leaf(m,b):
        empty = board & ~(m|b)
        slots = [field for field in sorted((e&empty for e in live(b)),key=int.bit_count)
                 for _ in range(2)]
        assignment = [-1]*len(slots)
        owner = [-1]*n
        spare = empty
        def augment(slot):
            nonlocal spare, visited
            choices = slots[slot]&~visited
            direct = choices&spare
            if direct:
                p = (direct&-direct).bit_length()-1
                spare ^= bits[p]
                owner[p] = slot
                assignment[slot] = p
                return True
            while choices:
                point = choices&-choices
                visited |= point
                p = point.bit_length()-1
                if augment(owner[p]):
                    owner[p] = slot
                    assignment[slot] = p
                    return True
                choices &= ~visited
            return False
        for slot in range(len(slots)):
            visited = 0
            if not augment(slot):
                raise ValueError("failed to find covering pairs")
        assignment += [i for i in range(n) if spare&bits[i]]
        mates = list(range(n))
        for a,b in zip(assignment[::2],assignment[1::2]):
            mates[a]=b
            mates[b]=a
        return bytes(33+v for v in mates)

    def parse(stream,m,b):
        nonlocal history
        history+=1
        pos=len(data)
        tag=next(stream)
        if tag==255:
            data.append(33)
            data.extend(leaf(m,b))
        elif tag==254:
            data.append(34)
            data.extend(bytes([33])*(6*n))
            empty=board&~(m|b)
            for _ in range(empty.bit_count()):
                p,q=next(stream),next(stream)
                child=parse(stream,m|bits[p],b|bits[q])
                offset=pos+1+6*p
                data[offset]=33+q
                data[offset+1:offset+6]=pointer(child)
        else:
            raise ValueError("bad tag")
        return pos

    def refl(s,p):
        x,y=p%4,p//4
        return (3-x if s&1 else x)+4*(height-1-y if s&2 else y)
    for f in sorted(source.glob('*.bin')):
        stream=iter(f.read_bytes())
        p,q=next(stream),next(stream)
        start=parse(stream,bits[p],bits[q])
        assert next(stream,None) is None
        for s in reversed(range(4)):
            p2=refl(s,p)
            data[7*p2:7*p2+7]=bytes([33+s,33+refl(s,q)])+pointer(start)
    assert min(data)>=33 and max(data)<127
    dest.write_bytes(data)
    print(height,history,len(data),flush=True)

if __name__=='__main__':
    source=Path(sys.argv[1])
    dest=Path(sys.argv[2])
    dest.mkdir(exist_ok=True,parents=True)
    for h in map(int,sys.argv[3:]):
        prepare(h,source/f'h{h}',dest/f'h{h}.dat')
