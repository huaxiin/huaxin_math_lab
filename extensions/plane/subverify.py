"""Separate verification of an opening table using explicit residual edge lists.
The input consists of literal cell indices, independent of the exploration log.
Only Python and a GCC-compatible C++17 compiler are needed.
"""
from pathlib import Path
import tempfile,subprocess,sys,time,os
from plane import board, geometric, check, minimal, basic_trials
ROOT=Path(__file__).resolve().parent
TEN=[8,11,8,11,8,8,11,11,11,8,11,8,8,8,11,11,31,11,8,28,11,31,28,8,28,28,31,31,31,28,31,28,28,28,31,31,28,31,28,31]
MORE=[8,11,8,11,8,8,11,11,11,8,8,6,8,5,6,11,8,11,8,28,11,31,28,8,28,28,31,11,33,28,28,28,28,28,31,33,28,31,28,34]
BEST=[8,11,8,11,8,8,11,11,11,8,8,8,8,8,11,11,8,11,8,28,11,31,28,11,28,28,31,33,33,28,28,28,28,28,31,33,28,31,28,34]
def after(g,b,w):
    return minimal(e&~(1<<b) for e in g if not e&(1<<w))
def maps(G,h):
    for ux,vy in ((1,1),(-1,1),(1,-1),(-1,-1)):
        perm=[]
        for j in range(4*h):
            y,x=divmod(j,4)
            perm.append((x if ux==1 else 3-x)+4*(y if vy==1 else h-1-y))
        if set(apply(e,perm)for e in G)==set(G):yield perm
def apply(e,perm):
    return sum(1<<p for i,p in enumerate(perm)if e>>i&1)
def tasks(h,A,B,G,table):
    n=4*h
    check(len(table)==n and all(0<=w<n and b!=w for b,w in enumerate(table)),'invalid reply')
    perms=list(maps(G,h))
    check(all(sorted(p)==list(range(n))for p in perms),'invalid symmetry')
    done=set()
    for b,w in enumerate(table):
        if (b,w)in done:continue
        g=after(G,b,w)
        for s in perms:
            a,c=s[b],s[w]
            check(set(apply(e,s)for e in g)==set(after(G,a,c)),'residual equality')
            done.add((a,c))
        yield b,w,g
    check(all((i,j)in done for i,j in enumerate(table)),'missed opening')
def verify(name,table,log,L=20,style=4,cap=125000000,start=0,end=None):
    hs,A,B,s=name.split('-')
    h=int(hs)
    G,U=geometric(h,A,B,int(s))
    sub=list(tasks(h,A,B,G,table))
    if name=='10-4444-4555-5':
        check(len(G)==44 and len(sub)==40,'unexpected goal or opening count')
        check(set(U)=={(1,6,1),(2,6,1),(3,6,1),(2,1,2),(3,2,2),(2,8,3),(3,7,3)},'unexpected seven classes')
    if name=='10-4444-4455-5':
        check(len(G)==44 and len(sub)==40,'unexpected goal or opening count')
        check(set(U)=={(2,6,1),(3,6,1),(2,1,2),(3,2,2),(2,8,3),(3,7,3)},'unexpected seven classes')
    sliced=sub[start:end]
    check(sliced,'nonempty verification range')
    print('Opening tasks',[(x,y)for x,y,g in sub],flush=True)
    with tempfile.TemporaryDirectory()as wd,open(log,'w',encoding='utf-8')as out:
        exe=Path(wd)/('prove.exe'if os.name=='nt'else 'prove')
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native',str(ROOT/'prove.cpp'),'-o',str(exe)],check=True)
        p=subprocess.Popen([str(exe),str(L),'3',str(style)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        def query(g,limit):
            check(len(g)<128 and all(0<e<1<<64 for e in g),'solver bounds')
            print(len(g),limit,*g,file=p.stdin,flush=True)
            r=list(map(int,p.stdout.readline().split()))
            check(len(r)==5,'solver output')
            return r
        def record(*a):print(*a,file=out,flush=True)
        t=time.time()
        try:
            basic_trials(query)
            record('START',name,len(G),'goals',len(U),'missing',len(sub),'distinct replies',L,style,cap)
            for b,w,g in sliced:
                r=query(g,cap)
                record('CHECK',b,w,*r,round(time.time()-t,3))
                check(r[0]==1,'reply unproved')
        finally:
            p.stdin.close();check(p.wait()==0,'abnormal solver termination')
        status='PASS' if sliced==sub else 'PARTIAL'
        record(status,name,len(sliced),'representatives checked')
        print(status,name,len(sliced),flush=True)
if __name__=='__main__':
    if '--best' in sys.argv:
        args=sys.argv[2:]
        verify('10-4444-4455-5',BEST,args[0]if args else 'audit154.log',19,4,350000000,*map(int,args[1:]))
    elif '--more' in sys.argv:
        args=sys.argv[2:]
        verify('10-4444-4555-5',MORE,args[0]if args else 'audit153.log',19,4,260000000,*map(int,args[1:]))
    else:
        verify('10-4554-4554-5',TEN,sys.argv[1]if len(sys.argv)>1 else 'recheck10.log')
