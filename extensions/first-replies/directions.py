"""Finite arithmetic behind the directional tests. The universal finite bound is in ManyDirections.lean."""
from itertools import product,permutations
from fractions import Fraction as Fr
from math import ceil

def charges():
    count=0
    for pattern in product((0,2,3),repeat=6):
        k=pattern.count(3)
        u=pattern.count(2)
        ok=True
        for omit,first in permutations(range(6),2):
            if pattern[first]!=3 and not any(pattern[j] for j in range(6) if j not in (first,omit)):
                ok=False
                break
        assert ok==((k+u>=3)or(k==2 and u==0))
        if not ok:continue
        q=sum(pattern)-6
        assert q>=0
        assert k<=2+Fr(q,3)
        if k==0:assert u>=3
        if u:assert k<=q
        assert u<=3*int(k==0)+2*q
        if k==1:assert q>=1
        count+=1
    print('PASS charge and surplus cases,',count,'of',3**6,'six-letter words pass the local tests.')
    for sets in product((0,1), repeat=4):
        for first in (-1,*range(4)):
            if first>=0 and not sets[first]:continue
            # Assign one direction, even if no first reply is seen.
            d=first if first>=0 else next((i for i in range(4)if sets[i]),0)
            is_multi=sum(sets)>=2
            weights=[3 if i==d else 2*is_multi for i in range(4)]
            assert sum(weights)==3+6*is_multi
            assert all(w>=2*sets[i]+int(i==first)for i,w in enumerate(weights))
            assert not is_multi or any(weights[i]==2 for i in (0,1))
    print('PASS all choices of immediate and observed directions.')

def stripcross():
    n=72
    heights=range(-2,4)
    box=set(product(range(n),heights))
    for side in ('H','V'):
        # Coordinate transpose handles the vertical orientation.
        board={(x,y) if side=='H' else (y,x) for x,y in box}
        wings=0
        for d in (0,1,-1):
            lanes=[{(x+d*t,t) if side=='H' else (t,x+d*t)for t in heights}for x in range(n)]
            seen=set.union(*lanes)
            assert all(len(q)==6 for q in lanes)
            assert len(seen)==6*n
            assert len(board-seen)==sum(abs(t*d)for t in heights)
            wings+=len(board-seen)
        assert wings==18
    assert 6*n-5*(n//6)*2-(6*n-4*(n//2))-wings==6
    print('PASS crossing geometry for both 72 by 6 orientations. Boundary =',wings,'gap = 6.')
    # A shift from zero to a positive count on the right/left forces the unique
    # new assigned site to be respectively rightmost/leftmost in that window.
    for word in product([0,1],repeat=8):
        mid=sum(word[1:7])
        from_left=not sum(word[:6]) and mid>0
        from_right=not sum(word[2:8]) and mid>0
        assert not(from_left and from_right)
        if from_left or from_right:assert mid==1
    for bits in product([0,1],repeat=12):
        if not any(bits) or sum(bits[3:9]):continue
        assert any(sum(bits[i:i+6])==1 for i in (0,1,2,4,5,6))
    ax=33+Fr(5*12,18)+Fr(n,6)
    diag=2*Fr(n,6)
    assert ax==Fr(145,3) and diag==24
    assert 3*ax+2==147 and 3*diag==72
    f=Fr(147,881)
    assert f==147*(6*f-1) and f-Fr(1,6)==Fr(1,5286)
    print('PASS exact limiting coefficients',ax,diag,'and ratio',f)
    assert ceil((10**6-12*2000)/6)==162667
    assert 6*(1000//6)-10==986
    assert 4*986==3944
    assert Fr(9-8,2*(8-1))==Fr(1,14)
    print('PASS rectangle and strip examples.')

def finite_bound():
    # Weights in the inequality for 18Z_H and the four boundary losses.
    h=18*33+60
    v=3*72
    cost=18*33+18*66*66+60*12*69+3*216*12*74
    assert (h,v,cost)==(654,216,704106)
    aa,dd,cc=Fr(h+v,6),Fr(2*v,6),Fr(2*cost,6)
    assert (aa,dd,cc)==(145,72,234702)
    alpha=max(aa+2,dd)
    edge=cc+2*6*5
    assert (alpha,edge)==(147,234762)
    # 6g <= alpha Q + edge L and Q <= 36g-6N+360L.
    finite=(alpha,alpha*6-1,(alpha*4*6*3*5+edge)/6)
    assert finite==(147,881,47947)
    print('PASS finite inequality: 147 mn <= 881 g + 47947 (m+n).')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use python without -O')
    charges()
    stripcross()
    finite_bound()

