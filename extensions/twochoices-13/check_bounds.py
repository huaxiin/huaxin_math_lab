"""Independent numerical witnesses. Python 3.10+, standard library only.
Run from any directory. No part of the Lean proof relies on this script.
"""
from itertools import combinations
from fractions import Fraction

def require(ok):
    if not ok:
        raise ValueError('check failed')

def targets(h, w):
    for dx,dy in [(1,0),(0,1),(1,1),(-1,1)]:
        for y in range(0,h-6*dy,6 if dy else 1):
            for x in range(max(0,-6*dx),min(w,w-6*dx),1 if dy else 6):
                yield [(x+i*dx,y+i*dy) for i in range(7)]

def test(h,w,mul,cap,n,expected):
    seen=set()
    lines=0
    for goal in targets(h,w):
        lines+=1
        require(len(goal)==len(set(goal))==7)
        require(all(0<=x<w and 0<=y<h for x,y in goal))
        for pair in combinations(sorted(goal),2):
            require(pair not in seen)
            seen.add(pair)
    excess=mul*lines-cap*h*w
    require(lines==n and len(seen)==21*n and excess==expected and excess>0)
    print(f'{h} x {w}: {lines} sets, {h*w} cells, {len(seen)} distinct pairs, excess {excess}')

def sigma(h):
    q=(h-1)//6
    return Fraction(1,6)+Fraction(3*q,6*q+1)

def numerical():
    test(13,631,8,5,5127,1)
    test(67,67,8,5,2816,83)
    test(25,553,14,9,8888,7)
    require(sigma(12)==Fraction(25,42)<Fraction(5,8)<sigma(13))
    require(sigma(24)==Fraction(73,114)<Fraction(9,14)<sigma(25))
    n=1000
    w=2*n*(n-6)+2*(n-6)**2
    score=4*w-15*n*n
    k=(score+81)//82
    m=(score+655)//656
    require((w,score,k,m)==(3964072,856288,10443,1306))
    print(f'1000 x 1000: {w} windows, score {score}, {k} choices, {m} actual errors')
    print('PASS numerical checks')

def tiny():
    # Replay the three-option opening, then test all two-option lists at z.
    from small import check_lists
    goals=[(0,1),(0,2,3),(1,2,4)]
    menu=[[1],[0,4],[3,4,0],[2],[2,1]]
    require(check_lists(goals,menu,False)[0])
    for y,z in combinations((0,1,3,4),2):
        table=[[a for a in range(5) if a!=x]for x in range(5)]
        table[2]=[y,z]
        require(not check_lists(goals,table,False)[0])
    print('PASS five-site example: all six two-entry choices at the centre fail')

if __name__=='__main__':
    numerical()
    tiny()

