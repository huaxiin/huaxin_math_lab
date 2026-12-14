"""Check a proposed panel, one opening at a time, with an exact transposition table.
An optional existing result table is only a list of proposed openings to replay.
No previously reported outcome is trusted during replay.
"""
from pathlib import Path
from plane import board, check, minimal
import os,subprocess,tempfile,time,sys
ROOT=Path(__file__).resolve().parent
def bits(u):
    while u:
        i=(u&-u).bit_length()-1
        yield i;u&=u-1

def symmetries(g,h):
    for s in range(4):
        f=tuple((3-i%4 if s&1 else i%4)+4*(h-1-i//4 if s&2 else i//4)for i in range(4*h))
        check(sorted(f)==list(range(4*h)),'coordinate permutation')
        if {sum(1<<f[i] for i in bits(e))for e in g}==set(g):yield f

def start(exe,g,level,style):
    p=subprocess.Popen([str(exe),str(level),'1539',str(style)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    print(len(g),*g,file=p.stdin,flush=True)
    return p

def rank(g,n,style):
    pv=[0,0,700,600,330,120,52,17,6,2]
    hv=[0,0,700,480,270,210,68,35,11,4]
    if style==1:pv=hv=[2048>>i for i in range(10)]
    score=[sum(pv[e.bit_count()] for e in g if e>>j&1)for j in range(n)]
    for b in sorted(range(n),key=lambda i:-score[i]):
        costs=score[:]
        for t in g:
            if t>>b&1:
                for w in bits(t):costs[w]+=hv[t.bit_count()]
        yield b,[i for i in sorted(range(n),key=lambda i:-costs[i])if i!=b]

def parse(name):
    h,A,B=name.split('-')
    return int(h),A,B

def replay(exe,name,log,level,style,limit,mode='hunt',plan=None):
    h,A,B=parse(name);n=h*4
    g=board(h,A,B);f=list(symmetries(g,h))
    check(n<=64 and len(g)<=64 and all(2<=e.bit_count()<=9 for e in g),'board dimensions')
    check(set(i for e in g for i in bits(e))==set(range(n)),'isolated cells')
    def rep(i):return min(t[i]for t in f)
    seen={}
    if plan:
        for l in Path(plan).read_text(encoding='utf-8-sig').splitlines():
            u=l.split()
            if u[:2]==['OK',name]:
                b,w=map(int,u[2:4])
                check(0<=b<n and 0<=w<n and b!=w,'bad move')
                seen[b]=w
    parent=start(exe,g,level,style)
    starttime=time.time()
    classified={};calls=expanded=0
    try:
        with open(log,'w',encoding='utf-8')as out:
            def note(*x):print(*x,file=out,flush=True)
            def query(b,w,budget):
                nonlocal calls,expanded
                print(b,w,budget,file=parent.stdin,flush=True)
                r=list(map(int,parent.stdout.readline().split()))
                check(len(r)==5 and r[0] in (-1,0,1),'invalid solver output')
                expanded+=r[1];calls+=r[2]
                note('TRY',b,w,*r,round(time.time()-starttime,2))
                return r
            def finish(b,w):
                classified[b]=w
                note('OK',name,b,w,'expanded',expanded,'time',round(time.time()-starttime,2))
            note('START',name,level,style,limit,mode,len(g),'goals',len(f),'symmetries')
            for b,W in rank(g,n,style):
                if rep(b)!=b:continue
                if mode=='replay':
                    check(b in seen,('missing reply',b))
                    w=seen[b]
                    check(query(b,w,limit)[0]==1,('unverified response',b,w))
                    finish(b,w)
                    continue
                if b in seen:W=[seen[b]]+[w for w in W if w!=seen[b]]
                live=(1<<n)-1-(1<<b)
                pending=[]
                for w in W:
                    if not live>>w&1:continue
                    ans=query(b,w,limit)
                    if ans[0]==1:
                        finish(b,w)
                        break
                    if ans[0]<0:
                        pending.append(w)
                        if len(pending)>=2:break
                        continue
                    # A verified attack based wholly on the returned cells
                    # also works against any response outside those cells.
                    live&=ans[-1]
                    live&=~(1<<w)
                if b not in classified:
                    if not live:
                        note('BLACK',name,b,expanded,calls)
                        return 0
                    note('UNKNOWN',b,pending)
                    if mode=='first':return -1
            ok=all(rep(i) in classified for i in range(n))
            note('TOTAL',name,len(classified),expanded,calls,round(time.time()-starttime,2))
            if ok:
                replies=[]
                for i in range(n):
                    v=next(z for z in f if z[rep(i)]==i)
                    w=v[classified[rep(i)]]
                    check(i!=w,'reply on occupied cell')
                    replies.append(w)
                note('TABLE',*replies)
                note('PASS',name)
                return 1
            return -1
    finally:
        parent.stdin.close();check(parent.wait()==0,'solver stopped abnormally')

def run(name,log,level,style,limit,mode='hunt',plan=None):
    with tempfile.TemporaryDirectory()as wd:
        exe=Path(wd)/('flex.exe'if os.name=='nt'else 'flex')
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native',str(ROOT/'flex.cpp'),'-o',str(exe)],check=True)
        result=replay(exe,name,log,level,style,limit,mode,plan)
        print('Result',name,result,flush=True)
        if mode=='replay':check(result==1,'incomplete replay')
if __name__=='__main__':
    run(sys.argv[1],sys.argv[2],*map(int,sys.argv[3:6]),*sys.argv[6:])
