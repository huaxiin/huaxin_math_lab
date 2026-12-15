"""4 x 8 vertical coverage under the stated port assumptions.
Python 3.10+, C++17. Commands from this folder:
  python -B vertical_check.py geometry
  python -B vertical_check.py flex
  python -B vertical_check.py prove
The two solvers represent positions differently and use exact equality.
A node limit, an error or an unresolved position cannot pass this check.
"""
from pathlib import Path
from itertools import product
from collections import Counter
import os,sys,time,tempfile,subprocess
from relay import family,need,goal,low,high,P

HERE=Path(__file__).resolve().parent
WIN=(0,1,0,4,0,1,1,4)
FIRST=(1,4,0,0,0,4,0,0)
def vertical(x,y,n):return goal(*(x+4*r for r in range(y,y+n)))
def base(soft):
    H=[goal(*(x+4*(y+x*d) for x in range(4)))for y in range(8)for d in (-1,0,1)if 0<=y+d*3<8]
    H+=low+[q<<16 for q in high]
    H+=[P[0],P[1]<<16]
    H+=[P[1]|((1<<32)if soft else 0),(P[0]<<16)|((1<<33)if soft else 0)]
    return family(H)
def goalset(row,soft):
    need(len(row)==8 and all(0<=n<=6 for n in row),'row')
    return family(base(soft)+tuple(vertical(j%4,0 if j<4 else k,8-k)
                                  for j,k in enumerate(row)if k))
def count(g):
    # Test the sets themselves on a periodic strip, independently of the score formula.
    ans=[]
    for x,y in product(range(4),range(8)):
        a=vertical(x,y,min(8-y,7));b=vertical(x,0,max(0,y-1))
        if any(t&a==t or t&b==t for t in g):ans.append((x,y))
    return ans
def geometry():
    need(len(base(False))==24 and len(base(True))==26,'bases')
    need(set(count(goalset(WIN,False)))=={(3,j)for j in range(8)}|{(1,0),(1,1),(2,1)},'11')
    need(set(count(goalset(FIRST,False)))=={(1,j)for j in range(8)}|{(0,0)},'9')
    for d in (-1,0,1):
        for y in range(8):
            masks={}
            for x in range(4):
                a,b=divmod(y+x*d,8)
                masks[a]=masks.get(a,0)|(1<<(x+4*b))
            need(any(t&v==t for t in base(True)for v in masks.values()),('missed four',y,d))
    # Conditional inner pair markers may be stricter than the two D4s, never count them
    # as guaranteeing a seven without the other end of a signalling channel.
    H=[tuple(map(int,z.strip()))for z in (HERE/'cap8.txt').read_text().splitlines()if z.strip()]
    need(len(set(H))==len(H)==52,'profiles')
    X=set(H+[a[4:]+a[:4]for a in H])
    def excluded(r):return any(all(x<=y for x,y in zip(a,r))for a in X)
    U=(1,4,3,4)*2
    for i,u in enumerate(U):need(excluded(tuple(u+1 if j==i else 0 for j in range(8))),('large',i))
    n=0
    for r in product(*(range(m+1)for m in U)):
        if sum(r)!=12 or r[:4]>r[4:]:continue
        need(excluded(r),('uncovered profile',r))
        n+=1
    need(n==2358,n)
    print('PASS geometry, scores 11 and 9, all',n,'profiles of score 12 up to reversal')
    # Every vertical 7 has a unique complete aligned four. The extensions
    # from it need not individually be <=1. Check all possible seven starts.
    for u,v in product(range(5),repeat=2):
        need((u+v>=3)==any(u>=m and v>=3-m for m in range(4)),'extension test')
    return H
def audit(name):
    H=geometry()
    if name=='geometry':return
    need(name in ('flex','prove'),'choose flex or prove')
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/('replay.exe'if os.name=='nt'else 'replay')
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native',str(HERE/(name+'.cpp')),'-o',str(exe)],check=True)
        engine=subprocess.Popen([str(exe),'20' if name=='flex' else '17','531' if name=='flex'else '3','4'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        visits=[0,0];t0=time.monotonic()
        def test(g,result,comment,cap=16000000):
            print(len(g),cap,*g,file=engine.stdin,flush=True)
            v=list(map(int,engine.stdout.readline().split()))
            need(len(v)==5 and v[0]==result,(comment,result,v))
            visits[0]+=v[1];visits[1]+=v[2]
            print(comment,'WHITE'if result else'BLACK',v[1],flush=True)
        try:
            for soft in (False,True):
                for i,r in enumerate(H):test(goalset(r,soft),0,('cap',int(soft),i,r))
            # A harder version of a task cannot be easier to defend.
            # Even in the weaker abstract game with two distinct open markers,
            # the optimum template has zero capacity at every unprotected
            # end of length <= 3. Longer ends of length <=6 cannot be protected
            # outright by the covered score-12 tests.
            for x,y in product(range(3),[0,5]):
                g=family(goalset(WIN,True)+(vertical(x,y,3)|(1<<34),))
                test(g,0,('short',x,y))
            # Positive results are also verifiable without the solvers using check8.cpp.
            for r in (FIRST,WIN):test(goalset(r,False),1,('win',sum(r)),55000000)
        finally:
            engine.stdin.close();need(engine.wait()==0,'engine error')
        print('PASS',name,'104 profiles, 6 short ends, 2 defences',visits,round(time.monotonic()-t0,2))
if __name__=='__main__':audit(sys.argv[1]if len(sys.argv)>1 else 'geometry')
