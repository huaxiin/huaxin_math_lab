"""Interfaces in runs with bounded total loss. Standard library only.
A pair of strings specifies white columns and vertical-pair starts
(a..d mean columns 0..3, with the other endpoint in the next row).
A key gives the reflection bit, the loss, and half the auxiliary
residue (7w-b-2h) mod 8. The start port is before row 4 of L.
"""
from profiles import extensions,S,L
from functools import lru_cache
from itertools import product
from collections import Counter
import sys
from pathlib import Path

if not __debug__:raise SystemExit('Enable assertions')
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'open'))
sys.path.insert(0,str(root/'periodic'))
from check_upper import earliest
from check_words import periodic

bridges={
    '010': ('02.1...02.13...2.13.02...3.',
            '....d........a.........b...'),
    '041': ('02.1...02.13...2.13...2.130..2.13...2.13..2..13.02...3.',
            '....d........a.....a.........a.....a.....a.........b...'),
    '062': ('02.1...02.13...2.13...2.130..2.1.0..2.1.0.02.1...02.1..302.1...02.1...02.13...2.13.0...13.02...3.',
            '....d........a.....a..........d.....d.....d.....d............d.....d........a.......c........b...'),
    '132': ('02.1...02.1..20.31...0.',
            '....d.....d........c...'),
    '140': ('02.1...02.13...2.13...2.130..2..30..2..30.1..03..2..031.2...31.2...31.20...1.20.3...20.31...0.',
            '....d........a.....a..........b.....b.....c.....b.........a.....a........d.......b........c...'),
    '143': ('02.1...02.13...2.13...2.130..2.13...2.13..2.31...2.31..2..31..20.31...0.',
            '....d........a.....a............a.....a.....a.....a.....a...........c...'),
}
gate=(0,0,1,0,-1,0)
initial=(7,4,6,2)
def mirror(word):
    return ''.join(str(3-int(c)) if c.isdigit() else chr(97+100-ord(c)) if c!='.' else c for c in word)
def split(word):
    return (''.join(c if c.isdigit() else '.' for c in word),
            ''.join(c if c.isalpha() else '.' for c in word))
def digit(c,o):
    return 0 if c=='.' else 1<<(ord(c)-ord(o))

def verify(key,w,v,close=True):
    flip,loss,res=map(int,key)
    end=initial[::-1] if flip else initial
    target=(gate[3:]+gate[:3]) if flip else gate
    pre,post=split(L[4:10]),split(S[-2:]+L[:4])
    if flip:post=tuple(mirror(t) for t in post)
    assert (w[:6],v[:6])==pre and (w[-6:],v[-6:])==post
    assert len(w)==len(v)
    n=len(w);z=list(initial);cost=0
    # The set after each row records the diagonal counts plus the number of
    # black cells already assigned, with every spare cell taken by Black.
    cur={(gate,0)}
    white=0
    for y in range(n):
        wh=digit(w[y],'0');st=digit(v[y],'a');prev=digit(v[y-1],'a')
        assert not (wh&st or wh&prev or prev&st)
        white+=wh.bit_count()
        for i in range(4):
            if (wh|st)>>i&1:
                t=(7 if wh>>i&1 else 6)-z[i]
                assert t>=0
                cost+=t; z[i]=1
            else:z[i]+=1
            assert z[i]<=7
        cur={(t,b+mask.bit_count()) for s,b in cur for t,mask,m in extensions(s,wh,wh|prev|st)}
        assert cur
    assert tuple(z)==end and cost==loss
    black,={b for s,b in cur if s==target}
    assert 22*white-3*black-10*n==cost
    assert (7*white-black-2*n)%8==2*res
    assert (white-black)%2==0 and (not close or white>=black)
    if close:
        near=[(y,t) for y in range(n) for t in range(y+1,min(y+7,n))
              if w[y]!='.' and w[y]==w[t]]
        assert near
        # Every vertical pair is useful even when the two ports abut
        # their ordinary neighbours. Check every combination directly.
        tail=mirror(L[4:10]) if flip else L[4:10]
        full=split(S[-2:]+L[:4])[0]+w+split(tail)[0]
        for y,c in enumerate(v):
            if c=='.':continue
            assert any(str(ord(c)-97) not in full[k:k+7] for k in range(y+1,y+7))
        print(key, 'height',n,'white',white,'black',black,'near',near[0])
    return white,black

def blocks():
    # A zero-loss transition of any prescribed even white excess <= 12.
    for j in range(31):
        word=L[4:]+S*j+L[:4]
        a,b=verify('000',*split(word),False)
        assert a-b==12-2*j
    for key,(w,v) in sorted(bridges.items()):
        a,b=verify(key,w,v)
        j=6+(a-b)//2
        assert 0<=j<=30
        extra=L[4:]+S*j+L[:4]
        if key[0]=='1':extra=mirror(extra)
        w0,v0=split(extra)
        assert (a+16+4*j)==(b+4+6*j)
        assert verify(key,w+w0,v+v0,False)==(a+16+4*j,b+4+6*j)
    # The shortest unit used in the proof needs no extra L.
    unit=L[:25]+'2.'+S*4
    assert len(unit)==55
    assert verify('010',*split(unit[4:]+unit[:4]))==(29,29)

@lru_cache(None)
def col(z):
    r,d=divmod(z,8)
    if r:return ((d+1+8*(r-1),0,0,int(r==1)),)
    out=[]
    if d<7:out.append((d+1,0,0,0))
    if 7-d<=2:out.append((1,7-d,1,0))
    if 0<=6-d<=2:
        for j in range(1,8-d):out.append((1+8*j,6-d,0,1))
    return tuple(out)
@lru_cache(None)
def choices(z,budget):
    out=[]
    for a in product(*(col(k) for k in z)):
        cost=sum(t[1] for t in a)
        if cost>budget:continue
        w=sum(t[2]<<i for i,t in enumerate(a))
        if w.bit_count()>1:continue
        v=sum(t[3]<<i for i,t in enumerate(a))
        if w==0 and v.bit_count()>2:continue
        out.append((tuple(t[0] for t in a),cost,w,w|v))
    return out
@lru_cache(None)
def diagonal(s,w,f):
    return set(t for t,b,n in extensions(s,w,f))
def no_cheap_flip():
    # Costs up to two: no duplicated transverse lines or white hits,
    # and two intersecting vertical spans would already cost >=3.
    start=(initial,gate,0);wanted=(initial[::-1],gate[3:]+gate[:3])
    work=[start];seen={start}
    for z,s,c in work:
        assert (z,s)!=wanted
        for u,d,w,f in choices(z,2-c):
            for new in diagonal(s,w,f):
                step=(u,new,c+d)
                if step not in seen:
                    work.append(step);seen.add(step)
    print('closure from port, loss <=2:',len(seen))
def classes():
    for fn,offset,least in [(earliest,60,[12,11,10,12]),(periodic,0,[0,4,6,8])]:
        got=[999]*4
        top=[-1]*4
        for h in range(304,380):
            t=fn(h);assert fn(h+76)==t+40
            for k in range(5):
                w=t+k;c=19*w-10*h+offset;r=(3*w-h)%4
                assert c>=least[r]
                got[r]=min(got[r],c)
                if k==0:top[r]=max(top[r],c)
        assert got==least
        surcharge=least if offset else [0,3,5,6]
        tail=[max(top[r]-surcharge[(r+3*k)%4] for r in range(4)) for k in range(4)]
        assert tail==([20,20,19,18] if offset else [22,24,26,20])
        print(fn.__name__,got,'top',top,'growth for k mod 4',tail)
    # For a flip of cost 3 and no unused cell, try closing by the
    # three opposite flips. Only residue 2 survives.
    least=[0,4,6,8]
    possible=[r for r in range(4) if all(3+c>=least[(r+j)%4] for j,c in [(2,3),(0,4),(3,4)])]
    assert possible==[2]
    # Circular lower constructions. H is the height after balancing
    # one witness of each listed type by the ordinary gaps.
    lengths={};white={}
    for key,(w,v) in bridges.items():
        a=len(w)-w.count('.')
        b=(22*a-10*len(w)-int(key[1]))//3
        j=6+(a-b)//2
        lengths[key]=len(w)+34+7*j
        white[key]=a+16+4*j
    for r,ks in enumerate([[],['041'],['062'],['143','140']]):
        h=sum(lengths[k] for k in ks);w=sum(white[k] for k in ks)
        assert (3*w-h)%4==r and 19*w-10*h==least[r]
        assert sum(int(k[0]) for k in ks)%2==0
        assert least[r]-len(ks)==[0,3,5,6][r]
        print('balanced periodic seed',r,h,w,'loss',least[r])
def separator():
    # Six complete rows. Every line inside is hit, and the first and
    # last row are white, so any new crossing target contains white.
    w={(x,y) for y in range(6) for x in range(4) if y in (0,5) or x==0}
    assert len(w)==12
    for d in (1,0,-1):
        for y in range(6):
            g={(x,y+d*x) for x in range(4)}
            if all(0<=b<6 for a,b in g):assert w&g
    assert all((x,y) in w for x in range(4) for y in (0,5))
if __name__=='__main__':
    blocks();no_cheap_flip();classes();separator()
    print('PASS: ports, bridges and four residues.')

