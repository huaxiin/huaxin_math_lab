"""Independent full replay of the least-deficit / largest-degree defensive rule."""
from functools import lru_cache, reduce
from operator import or_


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask &= mask - 1


def cap(height):
    cells = [(x, y) for x in range(4) for y in range(height)]
    goals = set()
    for dx, dy, size in ((0, 1, 7), (1, 0, 4), (1, 1, 4), (1, -1, 4)):
        for x, y in cells:
            line = [(x + dx*k, y + dy*k) for k in range(size)]
            if all(p in cells for p in line):
                goals.add(sum(1 << (4*b+a) for a,b in line))
    for x in range(4):
        goals.add(sum(1 << (4*y+x) for y in range(4)))
    for shape in [[(2,0),(1,1),(0,2)],[(1,0),(2,1),(3,2)],[(1,0),(0,1)]]:
        goals.add(sum(1 << (4*y+x) for x, y in shape))
    if len(goals) != {6:19, 7:26}[height]:
        raise ValueError("Incorrect geometric target family.")
    return tuple(goals)


@lru_cache(maxsize=48000)
def simplify(raw):
    kept = []
    for g in sorted(set(raw), key=lambda e:(e.bit_count(),e)):
        if not any(h & g == h for h in kept):
            kept.append(g)
    # A previously reserved pair may isolate fresh private endpoints.
    while kept:
        all_cells = repeated = two_endpoints = 0
        for g in kept:
            if g.bit_count() < 2 or (g.bit_count() == 2 and g & two_endpoints):
                return None
            if g.bit_count() == 2:
                two_endpoints |= g
            repeated |= all_cells & g
            all_cells |= g
        kept_next = [g for g in kept if (g & ~repeated).bit_count() < 2]
        if len(kept_next) != len(kept):
            kept = kept_next
            continue
        reserved = [g for g in kept if g.bit_count() == 2 and g & ~repeated]
        if not reserved:
            break
        shared = reduce(or_, reserved) & repeated
        return simplify(tuple(g & ~shared for g in kept if g not in reserved))
    return tuple(kept)


@lru_cache(maxsize=48000)
def deficit(goals):
    """Maximum matching in the bipartite graph of doubled target slots vs. cells."""
    owner = {}

    def augment(slot, seen):
        for cell in bits(goals[slot//2]):
            if cell in seen:
                continue
            seen.add(cell)
            prior = owner.get(cell)
            if prior is None or augment(prior,seen):
                owner[cell] = slot
                return True
        return False

    for slot in range(2*len(goals)):
        augment(slot,set())
    return 2*len(goals) - len(owner)


def remaining(goals,black,white):
    return simplify(tuple(g & ~black for g in goals if not g & white))


def responses(goals,black):
    for g in goals:
        if g.bit_count() == 2 and black & g:
            return (g ^ black,)
    return bits(reduce(or_,goals) ^ black)


@lru_cache(maxsize=16000)
def max_degree(goals):
    degree = {}
    for goal in goals:
        for p in bits(goal):
            degree[p] = degree.get(p, 0) + 1
    return max(degree.values(), default=0)


def choose(goals, black):
    candidates = []
    for white in responses(goals, black):
        child = remaining(goals, black, white)
        if child is None:
            continue
        missing = deficit(child)
        if missing == 0:
            return white, child
        key = (missing, -max_degree(child), white)
        candidates.append((key, child))
    if not candidates:
        raise ValueError(f"No safe reply after Black cell {black.bit_length()-1}.")
    key, child = min(candidates)
    return key[2], child


def verify(height):
    remaining_depth = {}
    total = leaves = 0

    def visit(goals):
        nonlocal total, leaves
        if goals in remaining_depth:
            return remaining_depth[goals]
        longest = 0
        for black in bits(reduce(or_, goals)):
            white, child = choose(goals, black)
            if white == black or not any(white & g for g in goals):
                raise ValueError("Illegal white move.")
            total += 1
            if deficit(child) == 0:
                leaves += 1
                child_depth = 0
            else:
                child_depth = visit(child)
            longest = max(longest, 1+child_depth)
        remaining_depth[goals] = longest
        return longest

    longest = visit(simplify(cap(height)))
    print(f"Height-{height} cap: {len(remaining_depth)} nonterminal families; {total} active Black choices; "
          f"{leaves} branches immediately paired; longest {longest} active rounds.")

def check_join(height):
    split = height // 2
    cells = {(x,y) for x in range(4) for y in range(height)}
    original = []
    for x,y in cells:
        for dx,dy,k in ((0,1,7),(1,0,4),(1,1,4),(1,-1,4)):
            g = frozenset((x+j*dx,y+j*dy) for j in range(k))
            if g <= cells:
                original.append(g)
    local = []
    for mask in cap(7):
        pts = [divmod(bit.bit_length()-1,4) for bit in bits(mask)]
        for shape in (frozenset((x,split-1-y) for y,x in pts),
                      frozenset((x,split+y) for y,x in pts)):
            if shape <= cells:
                local.append(shape)
    if not all(any(s <= g for s in local) for g in original):
        raise ValueError("A seam target was missed.")
    print(f"Height {height}: {len(original)} ordinary targets covered.")


if __name__ == "__main__":
    verify(7)
    for height in (13,14):
        check_join(height)
