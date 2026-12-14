"""An independent geometry reconstruction and finite minimax verification.
Needs a GCC-compatible C++17 compiler. Launch from this folder with Python 3.10+.
The optional --geometry switch skips all game solving.
"""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
import tempfile,os,subprocess,time,sys
from bridge_check import minimal,win
ROOT=Path(__file__).resolve().parent
D=[(1,0),(0,1),(1,1),(1,-1)]
def check(x,msg):
    if not x:raise ValueError(msg)
def encode(a):
    return sum(1<<(x+4*y)for x,y in a)
def board(h,A,B):
    raw=[]
    def add(cells):
        cells=list(cells)
        check(all(0<=x<4 and 0<=y<h for x,y in cells),'goal outside tile')
        check(len(cells)==len(set(cells)),'duplicate cell')
        raw.append(encode(cells))
    for y in range(h):
        add((x,y)for x in range(4))
    for start in range(h-3):
        add((x,start+x)for x in range(4))
        add((3-x,start+x)for x in range(4))
    for start in range(h-6):
        for x in range(4):add((x,start+i)for i in range(7))
    for word,near,sign in ((A,0,1),(B,h-1,-1)):
        check(len(word)==4,'four columns expected')
        for x,n in enumerate(word):add((x,near+sign*i)for i in range(int(n)))
        add((2-i,near+sign*i)for i in range(3))
        add((1+i,near+sign*i)for i in range(3))
    return minimal(raw)
def locate(h,s,x,y):
    i,u=divmod(x,4);j,v=divmod(y-s*i,h)
    return (i,j),(u,v)
def fragments(h,s,x,y,d,n=7):
    dx,dy=D[d];out=defaultdict(list)
    for m in range(n):
        a,b=x+m*dx,y+m*dy
        (i,j),(u,v)=locate(h,s,a,b)
        check((4*i+u,s*i+h*j+v)==(a,b),'lattice decomposition')
        out[i,j].append((u,v))
    F={k:encode(v)for k,v in out.items()}
    check(sum(x.bit_count()for x in F.values())==n,'lost cells')
    return F
def uncovered(G,h,s,n=7):
    missing={}
    for x,y,d in product(range(4),range(h),range(4)):
        marks=fragments(h,s,x,y,d,n)
        if not any(e&f==e for f in marks.values()for e in G):
            missing[x,y,d]=marks
    return missing
def flip(m):
    return sum(1<<(i^3)for i in range(m.bit_length())if m>>i&1)
def label(v,h):
    return ''.join(format((v>>(4*y))&15,'x') for y in range(h))
def geometric(h,A,B,s):
    G=board(h,A,B);U=uncovered(G,h,s)
    print('PANEL',h,A,B,s,len(G),'goals',flush=True)
    print('Protected',16*h-len(U),'of',16*h,'  Missing (x,y,d)',list(U),flush=True)
    print('Misses by direction', [sum(d==i for x,y,d in U)for i in range(4)],flush=True)
    return G,U
def basic_trials(run):
    import random
    rg=random.Random(143256)
    for i in range(300):
        n=rg.randint(3,10)
        raw=[sum(1<<j for j in rg.sample(range(n),rg.randint(2,n)))for _ in range(rg.randint(2,2*n))]
        g=minimal(raw)
        direct=win(g)
        a,m,b,e,r=run(g,100000)
        check(a==int(direct),'minimax comparison')
        if not a:check(not win(minimal(x for x in g if not x&~r)),'attack support')
    print('PASS 300 direct minimax controls',flush=True)
def prove(h,A,B,s,geom=False,barrier=False,limit=160000000,level=21,order=1,options=3):
    G,U=geometric(h,A,B,s)
    if (h,A,B,s)==(8,'4444','4554',3):
        check(len(G)==30,'8-row target count')
        check(set(U)=={(0,6,2),(1,4,1),(1,6,2),(2,4,1),(2,6,3),(2,7,2),(3,0,2),(3,5,3)},'8-row seven classes')
    if (h,A,B,s)==(9,'4444','4554',4):
        check(len(G)==37 and len(U)==8,'9-row target and missing counts')
    if geom:return
    with tempfile.TemporaryDirectory() as wd:
        exe=Path(wd)/('prove.exe'if os.name=='nt'else 'prove')
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native',str(ROOT/'prove.cpp'),'-o',str(exe)],check=True)
        def start(bits):
            return subprocess.Popen([str(exe),str(bits),str(options),str(order)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        def ask(g,cap):
            check(len(g)<128 and all(0<q<1<<64 for q in g),'C++ input limits')
            print(len(g),cap,*g,file=solver.stdin,flush=True)
            a=list(map(int,solver.stdout.readline().split()))
            check(len(a)==5,'solver returned a malformed result')
            check(a[0] in (0,1),'search limit reached, no conclusion')
            return a
        def stop():
            solver.stdin.close()
            check(solver.wait()==0,'solver exited abnormally')
        solver=start(14)
        try:basic_trials(ask)
        finally:stop()
        solver=start(level)
        try:
            t=time.time()
            a=ask(G,limit)
            print('BASE',*a,'time',round(time.time()-t,2),flush=True)
            check(a[0]==1,'tile has not been certified as defended')
        finally:stop()
        if not barrier:return
        symmetric=G==minimal(flip(e)for e in G)
        def norm(x):return min(x,flip(x)) if symmetric else x
        F=sorted({norm(f)for marks in U.values()for f in marks.values()},key=lambda x:(-x.bit_count(),x))
        solver=start(level)
        try:
            info={}
            for x in F:
                p=ask(minimal((*G,x|(1<<(4*h)))),limit)
                info[x]=p[0]
                print('WEAK',label(x,h),*p,flush=True)
            for window,marks in U.items():
                check(sum(info[norm(x)]for x in marks.values())<=1,'two viable weak fragments')
                # Here we verify the stronger statement that every fragment fails.
                check(not any(info[norm(x)]for x in marks.values()),'one weak fragment survives')
            print('PASS',len(F),'weak tests,',len(U),'individually incompatible seven classes',flush=True)
        finally:stop()
def main():
    if not __debug__:raise ValueError('Run without -O')
    geom='--geometry'in sys.argv
    if '--eight' in sys.argv or '--all'in sys.argv or not any(a in sys.argv for a in ('--nine','--ten')):
        prove(8,'4444','4554',3,geom,True)
    if '--nine'in sys.argv or '--all'in sys.argv:
        prove(9,'4444','4554',4,geom,False,119000000,21,4)
    if '--ten'in sys.argv or '--all'in sys.argv:
        from subverify import TEN,verify
        if geom:
            G,U=geometric(10,'4554','4554',5)
            check(len(G)==44 and len(U)==8,'ten-row geometry')
            G,U=geometric(10,'4444','4555',5)
            check(len(G)==44 and set(U)=={(1,6,1),(2,6,1),(3,6,1),(2,1,2),(3,2,2),(2,8,3),(3,7,3)},'asymmetric ten-row geometry')
            G,U=geometric(10,'4444','4455',5)
            check(len(G)==44 and set(U)=={(2,6,1),(3,6,1),(2,1,2),(3,2,2),(2,8,3),(3,7,3)},'ten-row 154 geometry')
        else:
            verify('10-4554-4554-5',TEN,'recheck10.log')
if __name__=='__main__':main()
