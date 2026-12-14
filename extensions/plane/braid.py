"""The two alternating 4 by 9 bands. Cells (x,y) have number x+4*y.
Run with no arguments for the geometry. --literal FILE re-solves all 36
post-opening positions with prove.cpp. --fast FILE re-solves with flex.cpp.
No input is taken from trace files.
"""
from collections import defaultdict,Counter
from itertools import product
from pathlib import Path
import os,sys,time,tempfile,subprocess
from plane import check,minimal,basic_trials
ROOT=Path(__file__).resolve().parent

def targets():
    H=[set(range(4*y,4*y+4)) for y in range(9)]
    V=[{x+4*y for y in range(0,4+(x>=2))}for x in range(4)]+[
       {x+4*y for y in range(4+(x>=2),9)}for x in range(4)]
    D=[{4*y+5*x for x in range(4)}for y in range(6)]+[
        {4*y+3+3*x for x in range(4)}for y in range(6)]
    E=[{2,5,8},{1,6,11},{24,29,34},{27,30,33}]
    small=[{1,4},{27,30}]
    T=tuple(frozenset(e) for e in H+V+D+E+small)
    A=tuple(sorted((e for e in T if not any(u<e for u in T)),key=lambda e:sorted(e)))
    check(len(set(A))==34 and Counter(map(len,A))=={2:2,3:3,4:25,5:4},'task list')
    return A
def goals():
    return tuple(sorted(sum(1<<i for i in e)for e in targets()))
def response(b):
    if b==1 or b==8:return 4
    if b in (24,30):return 27
    if b in (27,29):return 30
    return 1
def geometry():
    T=targets()
    def fragments(x,y,u,v,n):
        a=defaultdict(set)
        for t in range(n):
            i,r=divmod(x+u*t,4)
            j,q=divmod(y+v*t-4*(i%2),9)
            if i%2:q=8-q
            a[i,j].add(r+4*q)
        check(sum(map(len,a.values()))==n,'decomposition')
        return a
    def missing(u,v,n):
        bad=[]
        for x,y in product(range(8),range(9)):
            blocks=fragments(x,y,u,v,n)
            if not any(e<=b for b in blocks.values() for e in T):bad.append((x,y))
        return bad
    for dx,dy,n in [(1,0,7),(0,1,8),(1,1,7),(1,-1,7),(0,1,7)]:
        U=missing(dx,dy,n)
        print('DIRECTION',dx,dy,n,72-len(U),'of 72',U)
        if dx or n==8:check(not U,'line gap')
        else:
            expected=[(x,y)for x in range(8)for y in range(9)if y in ((1,5)if x<2 else (1,6)if x<4 else (1,5)if x<6 else (0,5))]
            check(expected==U,('vertical exceptions',expected,U))
    print('GOALS',len(T),'replies',*[response(i)for i in range(36)])
    print('PASS geometry. Local minimax is a separate check.')
def verify(log,start=0,end=36,level=19,limit=135000000):
    check(0<=start<end<=36,'not a test range')
    with tempfile.TemporaryDirectory()as wd,open(log,'w',encoding='utf-8')as f:
        exe=Path(wd)/('prove.exe'if os.name=='nt'else 'prove')
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native',str(ROOT/'prove.cpp'),'-o',str(exe)],check=True)
        p=subprocess.Popen([str(exe),str(level),'3','4'],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        def ask(g,cap):
            print(len(g),cap,*g,file=p.stdin,flush=True)
            r=list(map(int,p.stdout.readline().split()))
            check(len(r)==5,'solver output')
            return r
        def note(*xs):print(*xs,file=f,flush=True)
        try:
            basic_trials(ask)
            G=goals()
            t=time.time()
            note('START 4x9',len(G),start,end,level,limit)
            a=c=0
            for b in range(start,end):
                w=response(b)
                check(0<=w<36 and w!=b,'illegal opening')
                g=minimal(e&~(1<<b)for e in G if not e>>w&1)
                r=ask(g,limit)
                note('CHECK',b,w,*r,round(time.time()-t,3))
                check(r[0]==1,'opening not verified')
                a+=r[1];c+=r[2]
            note('PASS'if start==0 and end==36 else 'PARTIAL',end-start,a,c)
        finally:
            p.stdin.close();check(p.wait()==0,'solver termination')
def fast(log):
    import openings as o
    with tempfile.TemporaryDirectory()as wd:
        plan=Path(wd)/'first.txt'
        plan.write_text(''.join('OK 9-4455-5544 %d %d\n'%(i,response(i))for i in range(36)),encoding='utf-8')
        former=o.board
        try:
            o.board=lambda *args:goals()
            o.run('9-4455-5544',log,20,4,95000000,'replay',plan)
        finally:o.board=former
if __name__=='__main__':
    geometry()
    if len(sys.argv)>1:
        if sys.argv[1]=='--literal':verify(sys.argv[2],*map(int,sys.argv[3:]))
        elif sys.argv[1]=='--fast':fast(sys.argv[2])
        else:raise SystemExit('options are --literal and --fast')
