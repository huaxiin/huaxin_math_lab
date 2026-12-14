"""Verify the ten-row relay tests independently of the discovery scripts.
Labels '-' and '+' mean a hard guard of four on one side of the seam.
A digit means a vertical four plus one common marker for this group.
A dot (exploration only) means no additional obligation on this column.
"""
from pathlib import Path
from itertools import product
import tempfile,os,sys,subprocess,time
from plane import check,encode,minimal
from rectcheck import forced
ROOT=Path(__file__).resolve().parent

def labels(extra=False):
    # Restricted-growth strings name the parts by increasing least element.
    def step(s,k):
        if len(s)==4:
            yield s
            return
        for c in ('+-' if extra else '')+'0123'[:k+1]:
            yield from step(s+c,k+int(c==str(k)))
    return list(step('',0))

def setup(word,mode,h=10):
    check(len(word)==4 and mode in 'de','invalid parameters')
    G=[]
    # all complete horizontal fours, diagonal fours, vertical eights
    for dx,dy,n in ((1,0,4),(1,1,4),(1,-1,4),(0,1,8)):
        for x,y in product(range(4),range(h)):
            T=[(x+i*dx,y+i*dy) for i in range(n)]
            if all(0<=a<4 and 0<=b<h for a,b in T):G.append(encode(T))
    for end in range(2):
        def xy(x,y):
            return (3-x if end and mode=='e'else x,h-1-y if end else y)
        G.append(encode([xy(1,0),xy(0,1)]))
        G.append(encode([xy(1,0),xy(2,1),xy(3,2)]))
        G.append(encode([xy(2,0),xy(1,1),xy(0,2)]))
        for x,s in enumerate(word):
            G.append(encode(xy(x,j)for j in range(5)))
            v=encode(xy(x,j)for j in range(4))
            if s=='-+'[end]:G.append(v)
            if s.isdigit():G.append(v|1<<(4*h+4*end+int(s)))
    return minimal(G)

def plans(mode,h=10):
    a=4*(h-1)
    def top(i):return a-4*(i//4)+(3-i%4 if mode=='e'else i%4)
    B=[(1,4),(11,6)]
    P=[B[:1],[(4,1)],B]
    pairs=[(1,1),(0,0),(2,1),(1,2),(2,2),(0,1),(1,0)]
    return [P[u]+[(top(i),top(j))for i,j in P[v]]for u,v in pairs]+[[]]

# Optional first guesses for the pair sequence. Each proposed attack is solved afresh.
GUIDE={'d': '0010010111001001011100110111001101111001001101100100110111011001100111011100000000000000000000000000000000000000000000000000000000000000000000000000000', 'e': '0000000022000000002200000002002200222000000000000000000000000000000000000000000000000000010000000000000000100000000000100001100000000000010000011000111'}

def run(engine='prove',kind='parts',log='relay8-recheck.log'):
    check(engine in ('prove','flex'),'unknown checker')
    check(kind in ('parts','all'),'unknown test')
    W=labels(kind=='all')
    check(len(set(W))==len(W)==(151 if kind=='all'else 15),'enumeration')
    table={}
    with tempfile.TemporaryDirectory()as wd,open(log,'w')as f:
        exe=Path(wd)/('relay.exe' if os.name=='nt' else 'relay')
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17','-march=native',str(ROOT/(engine+'.cpp')),'-o',str(exe)],check=True)
        p=subprocess.Popen([str(exe),'18','515'if engine=='flex'else'3','4'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        t=time.time()
        print('START',engine,kind,len(W)*2,file=f,flush=True)
        try:
            for word,mode in product(W,'de'):
                G=setup(word,mode)
                K=plans(mode)
                first=int(GUIDE[mode][W.index(word)]) if kind=='all' else int(mode=='e')
                for j in [first]+[i for i in range(8)if i!=first]:
                    F=forced(G,K[j])
                    check(0<len(F)<=64 and all(0<x<2**64 for x in F),'invalid subgame')
                    if F not in table:
                        print(len(F),7800000 if j<7 else 50000000,*F,file=p.stdin,flush=True)
                        r=list(map(int,p.stdout.readline().split()))
                        check(len(r)==5 and r[0]in (-1,0,1),'truncated result')
                        table[F]=r
                    v=table[F]
                    print('TRY',word,mode,j,*v,round(time.time()-t,2),file=f,flush=True)
                    if v[0]==0:
                        print('ATTACK',word,mode,j,*K[j],file=f,flush=True)
                        break
                else:raise RuntimeError(('unproved',word,mode))
            print('PASS',len(W)*2,'local losses',len(table),'distinct queries',file=f,flush=True)
            print('PASS',len(W)*2,'local losses',len(table),'distinct queries',flush=True)
        finally:
            p.stdin.close();check(p.wait()==0,'solver abnormal exit')
if __name__=='__main__':run(*sys.argv[1:])
