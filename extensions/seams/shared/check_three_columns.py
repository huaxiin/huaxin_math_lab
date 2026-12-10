"""The maximum of three shared columns, with a genuine 4-by-20 equality example."""
from itertools import combinations


def goals(h):
    return {frozenset((x+i*dx,y+i*dy) for i in range(n))
            for x in range(4) for y in range(h)
            for dx,dy,n in ((1,0,4),(1,1,4),(1,-1,4),(0,1,7))
            if 0<=x+(n-1)*dx<4 and 0<=y+(n-1)*dy<h}


def analyze(rows, s, expected_count):
    cells = {(x,y):ch for y,row in enumerate(rows) for x,ch in enumerate(row)}
    black,white,empty = ({p for p,ch in cells.items() if ch==k} for k in "BW.")
    assert len(black)==len(white)==expected_count
    all_goals=goals(len(rows))
    assert not any(g<=black for g in all_goals)
    live=[g for g in all_goals if g.isdisjoint(white)]
    assert len(live)==3*(2 if len(rows)==11 else 10)
    assert all(len({x for x,y in g})==1 for g in live)
    lr=[set(),set()]
    for g in live:
        ys=[y for x,y in g]
        side=int(min(ys)+max(ys)>=2*s)
        lr[side].add(frozenset(g&empty))
    ports=set.union(set(),*lr[0]) & set.union(set(),*lr[1])
    assert ports=={(x,y) for x in range(3) for y in (s-1,s)}
    forced=[]
    for x in range(3):
        pair=frozenset({(x,s-1),(x,s)})
        if len(rows)==11:
            assert pair in lr[0] and pair in lr[1]
        else:
            lower=frozenset({(x,2),(x,4)})
            upper=frozenset({(x,11),(x,13)})
            assert lower in lr[0] and upper in lr[1]
            left_goal = pair|{(x,4)}
            right_goal = pair|{(x,11)}
            assert left_goal in lr[0] and right_goal in lr[1]
            assert not (left_goal<=right_goal or right_goal<=left_goal)
            assert left_goal-(lower|upper)==right_goal-(lower|upper)==pair
            assert not any(g<left_goal or g<right_goal for family in lr for g in family)
            forced.extend([lower,upper])
        forced.append(pair)
    assert all(not p&q for p,q in combinations(forced,2))
    assert all(any(pair<=g for pair in forced) for family in lr for g in family)
    print(f"Height {len(rows)}: {len(live)} live goals; {expected_count} rounds; "
          f"all {len(forced)} forced pairs fit and cover the board.")


if __name__=="__main__":
    eight=goals(8)
    trans=[g for g in eight if len(g)==4]
    assert len(trans)==18 and all(len(g&h)<=1 for g,h in combinations(trans,2))
    small=["...W" if y in (3,4) else "BBBW" for y in range(8)]
    analyze(small+["WWWW","WWWW","WW.."],4,18)
    larger=["...W" if y in (2,4,7,8,11,13) else "BBBW" for y in range(16)]
    analyze(larger+["WWWW","WWWW","WWWW","WW.."],8,30)
