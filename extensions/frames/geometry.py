"""Seven-in-a-row on a strip of width 10 with one initially vacant rectangle.

Coordinates are (column,row), both counted from zero. X is Black, O is White.
Types use 0 for a free end, 1 for the specified orientation of the strengthened
end, and 2 for its left-right reflection. The bottom end uses inward distance.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json

BASE = Path(__file__).resolve().parent
TYPES = ('00','10','11','12')


def require(p, why):
    if not p:
        raise ValueError(why)


def minimum(c, h):
    require(h >= 7 and c in TYPES, 'domain')
    if c == '00':
        return 2 + int(h == 15 or (h >= 19 and h % 7 == 5))
    if c == '10':
        return 5 + int(h % 7 == 0 or (h >= 18 and h % 7 == 4))
    return 9 - int(h == 11 or (h == 12 and c == '11'))


def targets(c,h):
    left = []
    for y in range(h):
        left.append(frozenset((x,y) for x in range(4)))
        if y+3 < h:
            left.append(frozenset((x,y+x) for x in range(4)))
            left.append(frozenset((x,y+3-x) for x in range(4)))
        if y+6 < h:
            for x in range(4):
                left.append(frozenset((x,y+j) for j in range(7)))
    for end,t in enumerate(c):
        if t=='0':
            continue
        for x in range(4):
            left.append(frozenset((x,h-1-j if end else j) for j in range(4)))
        for path in ([(2,0),(1,1),(0,2)], [(1,0),(2,1),(3,2)], [(1,0),(0,1)]):
            left.append(frozenset((3-x if t=='2' else x, h-1-y if end else y)
                                  for x,y in path))
    return set(left)


def irreducible(sets):
    # Every nonempty strict subset t of q contains a member of q.
    if frozenset() in sets:
        return {frozenset()}
    incident={}
    for t in sets:
        incident.setdefault(min(t),[]).append(t)
    return {q for q in sets if not any(t<q for p in q for t in incident.get(p,()))}


def sevens(H):
    for dx,dy in ((1,0),(0,1),(1,1),(-1,1)):
        for y in range(H):
            for x in range(10):
                if 0<=x+6*dx<10 and y+6*dy<H:
                    yield [(x+dx*j,y+dy*j) for j in range(7)]


def validate(c,h,top,rows):
    where = (c,h,top)
    s=len(rows)-h
    require(s == minimum(c,h) and 0<=top<=s, (where,'height'))
    require(all(len(w)==10 and set(w)<=set('XO.') for w in rows), (where,'symbols'))
    blank={(x,y) for y,line in enumerate(rows) for x,m in enumerate(line) if m=='.'}
    core={(x+3,y+top) for y in range(h) for x in range(4)}
    require(blank==core, (where,'vacant rectangle'))
    require(sum(r.count('X') for r in rows)==3*h+5*s, (where,'stone counts'))
    actual=set()
    n=0
    for line in sevens(len(rows)):
        n+=1
        ink={rows[y][x] for x,y in line}
        require(ink not in ({'X'},{'O'}), (where,'already won',line))
        if 'O' not in ink:
            actual.add(frozenset((x-3,y-top) for x,y in line if (x,y) in blank))
    require(n==4*len(rows)+18*(len(rows)-6), (where,'seven count'))
    coreA=irreducible(actual)
    coreB=irreducible(targets(c,h))
    require(coreA==coreB, (where,'mismatched goal',coreA^coreB))
    return n


@lru_cache(None)
def data():
    raw=json.loads((BASE/'examples.json').read_text(encoding='ascii'))
    d={(c,h):(top,rows) for c,h,top,rows in raw}
    require(len(d)==len(raw)==112, 'duplicate or missing base position')
    require(set(d)=={(c,h) for c in TYPES for h in range(7,35)}, 'base keys')
    return d


def make(c,h):
    """Generate the board for any h>=7."""
    require(c in TYPES and h>=7, 'domain')
    b=h if h<35 else 28+h%7
    t,rows=data()[c,b]
    if b==h:
        return t,rows[:]
    first=t+7
    block=rows[first:first+7]
    require(block==rows[first+7:first+14], 'no repeated word')
    require(all(line.count('X')==3 for line in block), 'bad repeat count')
    return t,rows[:first]+block*((h-b)//7)+rows[first:]


def lower_cases():
    # Return exactly the finite cases still needed after the counting and
    # deletion lemmas. When both ends have the same strength, reverse the
    # rows to assume top<=bottom. Type 12 also requires column reflection.
    for c in TYPES:
        caps=sum(a!='0' for a in c)
        first=3*caps
        for h in range(7, (56,42,28)[caps]):
            lower=first if h<14 else (8+16*caps+4)//5
            for s in range(lower,minimum(c,h)):
                for top in range(3*int(c[0]!='0'),s+1-3*int(c[1]!='0')):
                    if caps!=1 and 2*top>s:
                        continue
                    yield c,h,top,s-top


def audit():
    n=0
    for (c,h),(t,rows) in data().items():
        n+=validate(c,h,t,rows)
        if h>=28:
            word=rows[t+7:t+14]
            require(word==rows[t+14:t+21], 'period mismatch')
            require(all(r.count('X')==3 for r in word), 'unbalanced period')
    print('PASS 112 base boards,',n,'windows checked, 28 repeated words')
    for c in TYPES:
        for h in range(35,64):
            validate(c,h,*make(c,h))
    print('PASS 116 extra tests of period insertion')
    print('Finite lower-bound instances',Counter(c for c,*_ in lower_cases()))


if __name__=='__main__':
    import sys
    if len(sys.argv)==1:
        audit()
    else:
        t,n=sys.argv[1],int(sys.argv[2])
        k,rows=make(t,n)
        validate(t,n,k,rows)
        print(*rows,sep='\n')

