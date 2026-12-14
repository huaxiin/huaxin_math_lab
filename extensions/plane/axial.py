"""Ten-row certificate for (7,9,7,7). Both replay and independent verification."""
import openings as o
from plane import minimal, check, uncovered, encode
from pathlib import Path
import tempfile,subprocess,time,os
import sys
def goals(h,A,B):
    check(h==10 and A=='5555d' and B=='5555d','wrong axial profile')
    G=[e for e in o_original(h,'5555','5555') if e.bit_count()<=5]
    G.extend([(1<<1)|(1<<4),(1<<37)|(1<<32)])
    G=minimal(G)
    check(len(G)==38,'target count')
    for d,k in enumerate((7,9,7,7)):
        check(not any(p[2]==d for p in uncovered(G,h,0,k)),('missed line',d))
    return G
o_original=o.board
def make_new():
    # Generate the second task family entirely from points.
    R=[[(x,y)for x in range(4)]for y in range(10)]
    for i in range(7):
        for d in (-1,1):R.append([(x if d>0 else 3-x,i+x)for x in range(4)])
    R.extend([[(x,5*k+y)for y in range(5)]for k in (0,1)for x in range(4)])
    for f in (lambda x:x,lambda x:9-x):
        R.append([(2,f(0)),(1,f(1)),(0,f(2))])
        R.append([(1,f(0)),(2,f(1)),(3,f(2))])
        R.append([(1,f(0)),(0,f(1))])
    return minimal(encode(e)for e in R)
def responses():
    r=[]
    for b in range(40):
        if b in (1,37):w=b+3 if b==1 else b-5
        else:w=1 if b<20 else 37
        r.append(w)
    return r
def inspect():
    g=make_new()
    check(g==goals(10,'5555d','5555d'),'coordinate mismatch')
    for s in range(10):
        for d,k in enumerate((7,9,7,7)):
            check(not any(p[2]==d for p in uncovered(g,10,s,k)),('geometric failure',s,d))
    print('PASS coordinates, 38 goals, all ten offsets for (7,9,7,7)',flush=True)
    return g
def literal(log,start=0,end=None):
    from subverify import tasks
    g=inspect()
    L=list(tasks(10,'5555d','5555d',g,responses()))
    check(len(L)==20,'symmetry count')
    Q=L[start:end]
    check(Q,'empty check')
    with tempfile.TemporaryDirectory()as wd,open(log,'w')as f:
        exe=Path(wd)/('axis.exe'if os.name=='nt'else 'axis')
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17','-march=native',str(o.ROOT/'prove.cpp'),'-o',str(exe)],check=True)
        p=subprocess.Popen([str(exe),'19','3','4'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        t=time.time()
        try:
            print('START (7,9,7,7)',len(g),len(Q),file=f,flush=True)
            for b,w,h in Q:
                print(len(h),350000000,*h,file=p.stdin,flush=True)
                u=list(map(int,p.stdout.readline().split()))
                print('CHECK',b,w,*u,round(time.time()-t,2),file=f,flush=True)
                check(len(u)==5 and u[0]==1,'unverified axial reply')
            msg='PASS'if Q==L else'PARTIAL'
            print(msg,len(Q),'axial cases',file=f,flush=True)
            print(msg,len(Q),'axial cases',flush=True)
        finally:
            p.stdin.close();check(p.wait()==0,'checker abnormal exit')
if __name__=='__main__':
    if sys.argv[1]=='--literal':
        literal(sys.argv[2],*map(int,sys.argv[3:]));sys.exit()
    if sys.argv[1]=='--geometry':
        inspect()
        print('TABLE',*responses());sys.exit()
    o.board=goals
    o.run('10-5555d-5555d',sys.argv[1],21,4,126000000,*sys.argv[2:])
