"""Periodic four-column tile, upper witnesses, arithmetic and reduced OGF.
Use with check_periodic.cpp for the finite lower-bound lemma.
"""
from collections import deque
from pathlib import Path
import json
if not __debug__:
    raise SystemExit("Run without -O or -OO")

R={9,11,15,17,19,24,30,32,36,38,45,51,53,57,66,70,72,74}
X={8,16,22,29,37,43,50,58,64,71,79,92,113,134,155,231}
def periodic(h):
    return 0 if h<7 else (10*h+18)//19+int(h%76 in R)+int(h in X)

def ruled_out(h,t):
    if h==7:return 25-4*t>14-t
    s=19*t-10*h
    if s<0 or 3*t-h<4*((h+6)//7):return True
    if s>8 or h<13 or h<=5*s:return False
    # Test all allowable slack and overlap values. U_i=Q+A-4q_i.
    m=2*t-h
    for slack in range(s//6+1):
        B=s-6*slack
        for a in range(B//6+1):
            p=m-slack-a
            if p<0:continue
            q=t+p
            possible=[]
            for u in range(-6,4):
                if (q+a-u)%4 or not (-3*B<=4*u and 8*u<=3*B):continue
                if 8*u==3*B and 17*B>8*(p+a):continue
                possible.append(u)
            sums={0}
            for _ in range(4):
                sums={r+v for r in sums for v in possible}
            if 4*a in sums:return False
    return True

def two_representatives(demands):
    # Independent augmenting paths with a queue and explicit reconstruction.
    bycell={}
    selected={}
    for root in sorted(range(len(demands)),key=lambda i:len(demands[i])):
        waiting=deque([root])
        prev={}
        end=None
        while waiting and end is None:
            i=waiting.popleft()
            for cell in demands[i]:
                if cell in prev:continue
                prev[cell]=i
                if cell not in bycell:
                    end=cell
                    break
                waiting.append(bycell[cell])
        assert end is not None,('matching failed',root)
        while end is not None:
            i=prev[end]
            bycell[end]=i
            old=selected.get(i)
            selected[i]=end
            end=old
    assert len(set(selected.values()))==len(demands)
    assert all(selected[i] in d for i,d in enumerate(demands))
    return set(selected.values())

class Block:
    def __init__(self,n,W,P):
        self.n=n
        self.W=set(W)
        self.P={tuple(sorted(e)) for e in P}
        assert len(W)==len(self.W) and len(P)==len(self.P)
        self.free=set(range(4*n))
        for p in W:self.free.remove(p)
        for e in self.P:
            a,b=e
            assert a%4==b%4
            self.free.remove(a)
            self.free.remove(b)
        for x in range(4):
            for y in range(n-6):self.window([4*(y+i)+x for i in range(7)])
    def window(self,w):
        points=set(w)
        assert self.W&points or any(a in points and b in points for a,b in self.P)
    def join(self,next):
        for x in range(4):
            for j in range(1,7):
                tail={4*(self.n-i)+x for i in range(1,j+1)}
                head={4*i+x for i in range(7-j)}
                assert (self.W&tail or next.W&head or
                        any({a,b}<=tail for a,b in self.P) or
                        any({a,b}<=head for a,b in next.P))
    def certify(self,role=None):
        requests=[]
        def need(line,r=2):
            requests.extend([line&self.free]*r)
        for y in range(self.n):
            line=set(range(4*y,4*y+4))
            if not line&self.W:need(line)
        for d in (0,1):
            for y in range(self.n):
                cells=[4*((y+i)%self.n)+(3-i if d else i) for i in range(4)]
                line=set(cells)
                crossing=y+3>=self.n and role is not None
                if not crossing:
                    if not line&self.W:need(line)
                    continue
                split=self.n-y
                r=role[d*3+3-split]
                assert isinstance(r,int) and 0<=r<=2
                if line&self.W:
                    assert r==0
                else:
                    need(set(cells[:split]),r)
                    need(set(cells[split:]),2-r)
        used=two_representatives(requests)
        assert len(self.free-used)>=len(self.W)
        return len(requests)//2+len(self.P)
    def history(self):
        return tuple((4*self.n-x) in self.W for x in range(1,13))

def decode(word):
    assert len(word)%2==0
    n=len(word)//2
    W=[];P=[]
    for x in range(4):
        W.extend(4*y+x for y in range(n) if int(word[2*y],16)&(1<<x))
        v=[4*y+x for y in range(n) if int(word[2*y+1],16)&(1<<x)]
        assert len(v)%2==0
        P.extend(zip(v[::2],v[1::2]))
    return Block(n,W,P)

def gcd_mod3(a,b):
    def trim(q):
        while q and not q[-1]:q.pop()
        return q
    a=trim([x%3 for x in a]);b=trim([x%3 for x in b])
    while b:
        while len(a)>=len(b):
            k=len(a)-len(b)
            v=a[-1]*b[-1]%3
            for i,x in enumerate(b):a[i+k]=(a[i+k]-v*x)%3
            trim(a)
        a,b=b,a
    return [(x*a[-1])%3 for x in a]

def main():
    data=json.loads(Path(__file__).with_name("block_tables.json").read_text())
    loop=decode(data["repeat"])
    assert loop.n==76 and len(loop.W)==40
    loop.join(loop)
    start={}
    patterns=set()
    for entry in data["classes"]:
        h,word,k=entry
        r=h%76
        base=decode(word)
        assert h==base.n>=7 and r not in start and len(k)==6
        assert base.history()==loop.history()
        assert len(base.W)==periodic(h)
        start[r]=h
        base.join(base);base.join(loop);loop.join(base)
        base.certify(k)
        if tuple(k) not in patterns:
            assert loop.certify(k)==112
            patterns.add(tuple(k))
        for i in range(h,309+76,76):
            assert periodic(i)==periodic(h)+40*((i-h)//76)
    assert len(start)==76 and max(start.values())<=307
    remaining={h for h in range(7,308) if h<start[h%76]}
    for rec in data["finite"]:
        h,w,p=rec
        remaining.remove(h)
        one=Block(h,w,p)
        # Isolated cylinders can have a vertical pair across the cut.
        for x in range(4):
            for y in range(h-6,h):one.window([4*((y+j)%h)+x for j in range(7)])
        one.certify()
        assert len(w)==periodic(h)
    assert not remaining
    for h in range(7,308):
        assert all(ruled_out(h,t) for t in range(periodic(h))),(h,periodic(h))
        if h>=232:
            # The rule at t=ceil(10h/19) uses the same congruence and
            # loss at h+76 and t+40. The upper bound is constructive.
            t=(10*h+18)//19;s=19*t-10*h
            assert periodic(h+76)==periodic(h)+40
            assert (h%76 in R)==(s<8 and (3*t-h)%4>max(0,s//2-1))
    assert periodic(231)==123 and periodic(307)==162
    N=[periodic(j)-periodic(j-1)-periodic(j-76)+periodic(j-77) for j in range(309)]
    D=[1,-1]+[0]*74+[-1,1]
    assert N[-1]==1 and sum(N)==40
    assert sum(x*(-1)**i for i,x in enumerate(N))==0
    assert gcd_mod3(N,D)==[1,1]
    print("PASS 76 infinite classes, 1 loop, %d interfaces, %d isolated heights."%(len(patterns),len(data["finite"])))
    print("Least translation period 76, increment 40, first height 232.")
    print("Reduced denominator (1-z)(1-z^76)/(1+z).")
    print("e_per(7)=4, e_per(27)=%d, e_per(231)=123, e_per(307)=162."%periodic(27))
if __name__=="__main__":main()
