"""When a layer is thinner than six rows a real target may meet three
pieces. Reconstruct the exact obligation on the middle piece in coordinates.
"""
from collections import Counter
from functools import cache
from itertools import product
from middle import S,HEIGHTS,root,goals,need,weaker,check_tree
from four import safe

def strongest(without=()):
    return [i for i,u in enumerate(S) if i not in without and not any(
        weaker(u,v)for j,v in enumerate(S)if i!=j and j not in without)]

@cache
def real(h):
    out=set()
    for x in range(4):
        for y in range(-6,h+6):
            for dx,dy,k in [(1,0,4),(1,1,4),(-1,1,4),(0,1,7)]:
                line=[(x+a*dx,y+a*dy)for a in range(k)]
                if any(i<0 or i>=4 or j>=h+6 for i,j in line):continue
                center=frozenset(4*j+i for i,j in line if 0<=j<h)
                if not center:continue
                lo=frozenset(4*(-1-j)+i for i,j in line if j<0)
                hi=frozenset(4*(j-h)+i for i,j in line if j>=h)
                out.add((lo,center,hi))
    return out

@cache
def restrictions(h,i,j):
    low=list(goals(6,S[i],True))
    high=list(goals(6,S[j],True))
    local=set()
    for left,center,right in real(h):
        if any(g<=left for g in low)or any(g<=right for g in high):continue
        local.add(center)
    return sorted((g for g in local if not any(t<g for t in local)),key=lambda v:sum(1<<x for x in v))

def validate():
    big=strongest()
    rest=strongest((41,))
    need(len(big)==9 and len(rest)==12 and 41 in big)
    for i,u in enumerate(S):
        targets=big if i==41 else rest
        need(any(weaker(u,S[j])for j in targets),'no maximal extension')
    expected=set()
    for h in range(1,6):
        pool=(set(rest)|{41}) if h==4 else set(big)
        need(all(any(weaker(u,S[j]) for j in pool if j!=41 or h!=4 or i==41)
                 for i,u in enumerate(S)),'weakening')
        for i,j in product(pool,repeat=2):
            if (h,i,j)!=(4,41,41):expected.add((h,i,j))
    stat=Counter()
    for row in (root/'thin.dat').read_text('ascii').splitlines():
        h,i,j,k,*data=map(int,row.split())
        need(k>0 and k<len(data),'invalid sample size')
        masks,tree=data[:k],data[k:]
        need(masks==[sum(1<<x for x in g) for g in restrictions(h,i,j)],'wrong short-block goals')
        need((h,i,j)in expected,'unexpected case')
        expected.remove((h,i,j))
        check_tree(restrictions(h,i,j),tree,h,stat)
    need(not expected,'missing case')
    need(S[41]==((4,5,5,4),3))
    core=restrictions(4,41,41)
    need(len(core)==16)
    game=tuple(sorted(sum(1<<x for x in e)for e in core))
    need(safe(game),'exceptional middle')
    print('PASS 492 thin-layer obstructions',dict(stat),'and the 16-goal four-row exception',flush=True)

if __name__=='__main__':validate()

