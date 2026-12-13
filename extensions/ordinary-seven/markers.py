"""Verify finite geometric facts used in the area arguments."""
from board import FIVE,lines
from collections import Counter
from math import factorial
K=140
def examples(h,typ):
    assert 7<=h<=127
    bounds={}
    # When h<64 these patches have the full board height.
    for y in range(h):
        for x in range(K):
            if x in (0,K-1) or (h>=64 and y in (0,h-1)) or (x+2*y)%7==0:
                bounds[x+y*K]='W'
    island=FIVE if typ=='R' else ('.......',)
    a=(K-7)//2
    b=(h-len(island))//2
    for x in range(a-1,a+8):
        for y in range(max(0,b-1),min(h,b+len(island)+1)):
            bounds[x+K*y]='W'
    for y,s in enumerate(island):
        for x,v in enumerate(s):bounds[x+a+K*(y+b)]=v
    assert 4*len(bounds)<=K*h
    c=Counter(bounds.values())
    low=c['B']-c['W']-(K*h-len(bounds))
    high=c['B']-c['W']+(K*h-len(bounds))
    assert low<=-(K*h//2) and high>=K*h//2
    # In the worst completion every unassigned cell is nonwhite.
    wanted=[]
    if typ=='R':
        wanted.extend([tuple(a+i+K*b for i in range(7)),
            tuple(a+1+K*(b+i) for i in range(7)),
            tuple(a+i+K*(b+i) for i in range(7))])
    else:
        wanted.append(tuple(a+i+K*b for i in range(7)))
    return bounds,set(wanted)

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    assert all(len({(t*(dx+2*dy))%7 for t in range(7)})==7
               for dx,dy in ((1,0),(0,1),(1,1),(1,-1)))
    assert 6**6//(2**2*3**3)==432>2**7
    worst=0
    for h in range(7,128):
        assert 4*(2*h+81+K*h//7+(2*K if h>=64 else 0))<=K*h
        for typ in ('R','I/J'):
            fixed,only=examples(h,typ)
            worst=max(worst,len(fixed)/(h*K))
            # Any line not meeting the central 7 by 7 has a white of
            # residue zero. Enumerate every direction near that square.
            x0=(K-7)//2-6
            y0=max(0,(h-7)//2-6)
            region_height=min(h-y0,20)
            seen=set()
            for g in lines(19,region_height):
                true=tuple(x0+i%19+K*(y0+i//19) for i in g)
                if all(fixed.get(t)!='W' for t in true):
                    seen.add(true)
            assert seen==only,(h,typ,seen)
    # An additional exhaustive check on full tiles including all outer rows.
    for h in [7,8,9,27,63,64,65,127]:
        for typ in ('R','I/J'):
            fixed,only=examples(h,typ)
            live={g for g in lines(K,h) if all(fixed.get(t)!='W' for t in g)}
            assert live==only
    print('PASS forced residues, capacity in 242 cases, worst fraction',round(worst,7))
    print('PASS ordinary sevens in all marker neighborhoods and 16 whole tiles')
    assert (127+12)*(140+12)==21128
    # The rare-sign bound in the proof uses (8+16-46)/256 < -1/32.
    assert 1/32+1/16-23/128 < -1/32

if __name__=='__main__':main()

