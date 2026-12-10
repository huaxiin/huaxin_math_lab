"""Exact conflict-driven gluing at a horizontal cut in a four-column tile."""
from functools import lru_cache
from itertools import combinations
from check_glue import bits, minimal, pairing, targets, union


def common_vertical_pairs(left, right):
    """A shared pair must lie in some goal on each side."""
    pairs = set()
    for g in left:
        for h in right:
            for u, v in combinations(bits(g & h), 2):
                if (u.bit_length()-v.bit_length()) % 4:
                    raise ValueError("goal families do not form an ordinary horizontal cut")
                pairs.add(u | v)
    return pairs


def clean_seam_obstruction(height, cut, white):
    """Test on a full ordinary tile: seven consecutive white-free rows suffice."""
    for start in (cut-4,cut-3):
        if 0 <= start and start+7 <= height:
            slab = ((1 << 28)-1) << (4*start)
            if not white & slab:
                return True
    return False


@lru_cache(maxsize=64)
def ordinary_halves(height, cut):
    goals = tuple(targets(height))
    return (tuple(g for c,g in goals if c<2*cut),
            tuple(g for c,g in goals if c>=2*cut))


def pair_on_tile(height,cut,black,white,statistics=None):
    """Pair an ordinary position. Cell (x,y) uses bit 4*y+x."""
    if not 0<cut<height or black<0 or white<0 or black&white or (black|white).bit_length()>4*height:
        raise ValueError("invalid cut or position")
    if clean_seam_obstruction(height,cut,white):
        if statistics is not None:
            statistics.update(nodes=1,conflicts=0,common_branches=0,clean_obstruction=True)
        return None
    left,right=ordinary_halves(height,cut)
    return glue_at_cut(tuple(g&~black for g in left if not g&white),
                       tuple(g&~black for g in right if not g&white),statistics)


def peel(left, right):
    """Fix forced/private pairs valid on the full board before allocating ports."""
    chosen = []
    while True:
        # Keep one labelled representative for each inclusion-minimal goal.
        left_set = set(left)
        goals = minimal((*left,*right))
        left = tuple(g for g in goals if g in left_set)
        right = tuple(g for g in goals if g not in left_set)
        if not goals or goals[0].bit_count() < 2:
            return left, right, tuple(chosen)
        if goals[0].bit_count() == 2:
            p = goals[0]
        else:
            seen = repeated = 0
            for g in goals:
                repeated |= seen & g
                seen |= g
            p = 0
            for g in goals:
                nodes = iter(bits(g & ~repeated))
                a,b = next(nodes,0),next(nodes,0)
                if b:
                    p = a | b
                    break
            if not p:
                return left,right,tuple(chosen)
        chosen.append(p)
        left = tuple(g & ~p for g in left if g & p != p)
        right = tuple(g & ~p for g in right if g & p != p)


def glue_at_cut(left, right, statistics=None, *, simplify=True):
    """Return a matching or None. The input contains residual goals after a cut."""
    if simplify:
        left, right, forced = peel(left, right)
    else:
        left, right, forced = minimal(left), minimal(right), ()
    candidates = common_vertical_pairs(left, right)
    partners = {}
    for p in sorted(candidates):
        for u in bits(p):
            partners.setdefault(u, []).append(p)
    if statistics is None:
        statistics = {}
    statistics.update(nodes=0, conflicts=0, common_branches=0, peeled=len(forced),
                      ports=(union(left) & union(right)).bit_count())

    @lru_cache(maxsize=None)
    def solve(left_only, right_only, shared):
        statistics["nodes"] += 1
        used = union(shared)
        def local(goals, forbidden):
            return pairing(minimal(g & ~(used | forbidden) for g in goals
                                   if not any(p & g == p for p in shared)))
        lmatch = local(left, right_only)
        if lmatch is None:
            return None
        rmatch = local(right, left_only)
        if rmatch is None:
            return None
        # The same edge is compatible on both sides. Other common endpoints
        # used by the two witnesses create a real conflict.
        identical = set(lmatch) & set(rmatch)
        conflict = (union(lmatch) & union(rmatch)) & ~union(identical)
        if not conflict:
            return tuple(sorted(set(shared) | set(lmatch) | set(rmatch)))
        statistics["conflicts"] += 1
        taken = used | left_only | right_only
        used_columns = {(p.bit_length()-1) % 4 for p in shared}
        def options(u):
            if (u.bit_length()-1) % 4 in used_columns:
                return []
            return [p for p in partners.get(u,[]) if not p & taken]
        u = min(bits(conflict), key=lambda bit: (len(options(bit)), bit))
        for l, r in ((left_only | u, right_only), (left_only, right_only | u)):
            answer = solve(l, r, shared)
            if answer is not None:
                return answer
        for p in options(u):
            statistics["common_branches"] += 1
            answer = solve(left_only, right_only,tuple(sorted((*shared,p))))
            if answer is not None:
                return answer
        return None

    out = solve(0, 0, ())
    return None if out is None else forced + out
