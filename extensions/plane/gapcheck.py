"""A local obstruction and the best coverage in a restricted ten-row family.
There are 39 replies to the prescribed first black move. Re-solve all.
"""
from plane import board,check,minimal,geometric,flip
from itertools import product
from pathlib import Path
import sys,subprocess,tempfile,os,time
ROOT=Path(__file__).resolve().parent
def compare():
    G=board(10,'4444','4545')
    def transform(x,s):
        v=0
        for i in range(40):
            if not x>>i&1:continue
            y,z=divmod(i,4)
            if s&1:z=3-z
            if s&2:y=9-y
            v|=1<<(4*y+z)
        return v
    trials=0
    for T in product('45',repeat=8):
        if T.count('5')>1:continue
        trials+=1
        H=board(10,''.join(T[:4]),''.join(T[4:]))
        check(any(all(any(q&transform(e,s)==q for q in H)for e in G)for s in range(4)),'lost profile not implied')
    check(trials==9,'expected nine assignments')
    print('Nine stronger profiles checked')
    return G
def ordinary(engine,p,cap):
    start=time.time()
    def query(g):
        check(0<len(g)<=64 and all(x>0 and x<1<<40 for x in g),'solver bounds')
        print(len(g),cap,*g,file=p.stdin,flush=True)
        r=list(map(int,p.stdout.readline().split()))
        check(len(r)==5 and r[0]in (-1,0,1),'invalid checker response')
        return r
    g=compare()
    b=28
    total=0
    print('START',engine,len(g),'goals','black at',b,flush=True)
    for w in range(40):
        if w==b:continue
        g1=minimal(q&~(1<<b)for q in g if not q&(1<<w))
        result=query(g1)
        print('REPLY',w,*result,round(time.time()-start,2),flush=True)
        check(result[0]==0,'unverified defence')
        total+=result[1]
    print('PASS',engine,39,'replies',total,'expanded',round(time.time()-start,2),flush=True)
def run(engine):
    check(engine in ('flex','prove'),'engine')
    with tempfile.TemporaryDirectory()as temp:
        exe=Path(temp)/('gap.exe'if os.name=='nt'else 'gap')
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native',str(ROOT/(engine+'.cpp')),'-o',str(exe)],check=True)
        p=subprocess.Popen([str(exe),'19','515'if engine=='flex'else'3','4'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        try:ordinary(engine,p,125000000)
        finally:
            p.stdin.close()
            check(p.wait()==0,'checker abnormal exit')
if __name__=='__main__':run(sys.argv[1]if len(sys.argv)>1 else 'flex')
