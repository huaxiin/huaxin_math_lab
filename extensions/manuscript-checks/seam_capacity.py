"""Static capacity of a seam and dynamic hitting times for its two four-row caps."""
from functools import cache
from itertools import combinations
from seam_checks import bits, point, seam


def static_capacities():
    goals = seam()
    vertical = [((1 << 7)-1) << i for i in range(6)]

    @cache
    def min_pairs(free, pending):
        if not pending:
            return 0
        options = min((vertical[i] & free for i in range(6) if pending >> i & 1),
                      key=int.bit_count)
        best = 50
        for a, b in combinations(bits(options), 2):
            pair = a|b
            hit = sum(1<<i for i, window in enumerate(vertical) if window & pair == pair)
            best = min(best, 1+min_pairs(free ^ pair, pending & ~hit))
        return best

    centers = [sum(point(c,r) for c in range(4)) for r in range(-2,2)]
    @cache
    def costs(used):
        values=[]
        for c in range(4):
            free=sum(1<<r for r in range(12) if not (point(c,r-6)&used))
            values.append(min_pairs(free,63))
        return sum(values) if max(values)<50 else 50

    def search(lines, depth, used, limit):
        if costs(used)+len(lines)>limit:
            return False
        if depth==len(lines):
            return True
        return any(search(lines,depth+1, used | a | b,limit)
                   for a,b in combinations(bits(lines[depth]&~used),2))

    for k in range(5):
        count=sum(search(tuple(s)+tuple(goals[:6]),0,0,24) for s in combinations(centers,k))
        assert count==(1,4,6,0,0)[k], (k,count)
    lines=tuple(centers[1:3])+tuple(goals[:6])
    assert search(lines,0,0,14) and not search(lines,0,0,13)


def hitting_time(lines):
    full=(1<<16)-1
    @cache
    def solve(black,white):
        free=full&~(black|white)
        active=[line for line in lines if not line&white]
        if not active:
            return 0
        if any((line&free).bit_count()<=1 for line in active):
            return 99
        worst=0
        for b in bits(free):
            best=99
            for w in bits(free^b):
                best=min(best,1+solve(black|b,white|w))
                if best<=worst: break
            worst=max(worst,best)
            if worst>=99: return 99
        return worst
    result=solve(0,0)
    solve.cache_clear()
    return result


def caps():
    halves=[sum(point(c,r) for r in rr for c in range(4)) for rr in [range(-4,0),range(4)]]
    diagonals=seam()[:6]
    assigned=[[],[]]
    for i,g in enumerate(diagonals):
        counts=[(g&h).bit_count() for h in halves]
        side=(i//3 if counts[0]==counts[1] else counts.index(max(counts)))
        assigned[side].append(g&halves[side])
    for side in range(2):
        first=-4+4*side
        local=assigned[side]+[sum(point(c,first+j) for j in range(4)) for c in range(4)]
        height=range(first,first+4)
        center=local+[sum(point(c,r) for c in range(4)) for r in height if -2<=r<=1]
        full=local+[sum(point(c,r) for c in range(4)) for r in height]
        full += [sum(point(c,first+(c if d==1 else 3-c)) for c in range(4)) for d in (-1,1)]
        for goals, deadline in [(center,5),(full,7)]:
            value=hitting_time(tuple(x>>(4*(first+6)) for x in goals))
            assert value==deadline,(side,value,deadline)


if __name__=='__main__':
    static_capacities()
    print('Static capacities verified, including 14 pairs for the two central rows.',flush=True)
    caps()
    print('Four-row caps hit the central system in 5 white moves and the full system in 7.')
