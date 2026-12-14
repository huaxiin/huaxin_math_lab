"""Verify geometric clauses, local losses, and clausal refutations, offline.
Uses plane.py for the exact integer decomposition. No SAT solver needed.
"""
import os,json,sys,subprocess,time,tempfile,gzip
from itertools import combinations,product
from pathlib import Path
from collections import defaultdict
from plane import fragments,check,flip,minimal
from functools import cache
ROOT=Path(__file__).resolve().parent

def rowsym(x,h):
    return sum(((x>>(4*j))&15)<<(4*(h-1-j))for j in range(h))
def pattern(G):
    start=min(((x&-x).bit_length()-1)//4 for x in G)
    x=tuple(e>>(4*start)for e in G)
    r=max((e.bit_length()+3)//4 for e in x)
    return min(tuple(sorted(z))for y in (x,tuple(rowsym(e,r)for e in x))for z in (y,[flip(e)for e in y]))
def placements(K,h):
    m=max((e.bit_length()+3)//4 for e in K)
    for y in (K,tuple(rowsym(e,m)for e in K)):
        for x in (y,tuple(flip(e)for e in y)):
            for shift in range(h+1-m):
                yield tuple(sorted(e<<(4*shift)for e in x))

def clauses(h,s,lengths=(7,7,7,7)):
    windows=[];elements=set()
    for x,y,d in product(range(4),range(h),range(4)):
        w=tuple(sorted({p for p in fragments(h,s,x,y,d,lengths[d]).values() if p.bit_count()>=2}))
        windows.append(w);elements.update(w)
    T=sorted(elements,key=lambda x:(x.bit_count(),x))
    v={x:i+1 for i,x in enumerate(T)}
    def cell(j):return len(T)+1+j
    pairs=[p for p in T if p.bit_count()==2]
    C=[tuple(v[p]for p in w)for w in windows]
    for p,q in combinations(T,2):
        if p&q==p:C.append((-v[p],v[q]))
    for j in range(4*h):
        at=[v[p]for p in pairs if p>>j&1]
        for a,b in combinations(at,2):C.append((-a,-b))
        for a in at:C.append((-a,cell(j)))
        C.append(tuple([-cell(j)]+at))
    for q in T:
        if q.bit_count()<=2:continue
        z=[j for j in range(4*h)if q>>j&1]
        for i in z:
            C.append(tuple([-v[q]]+[v[p]for p in pairs if p&q==p]+[-cell(j)for j in z if j!=i]))
    return v,C,len(T)+4*h

def refute(axioms,n,proof):
    # Check each new clause by reverse unit propagation. Maintain two watched
    # literals per nonunit clause. Watch changes persist across checks, but
    # all truth assignments are reset each time.
    watch=[[]for _ in range(2*n+1)]
    unit=[]
    def add(g):
        k=list(g)
        check(len(k)==len(set(k))and all(0<abs(x)<=n for x in k),'invalid literal')
        if len(k)<2:unit.append(k[0]if k else 0)
        else:
            watch[k[0]].append(k);watch[k[1]].append(k)
    def conflict(assumptions):
        q=unit+assumptions
        known=bytearray(2*n+1)
        for a in q:
            if a==0 or known[-a]:return True
            if known[a]:continue
            known[a]=1
            w=watch[-a]
            j=0
            while j<len(w):
                g=w[j]
                if g[1]!=-a:g[0],g[1]=g[1],g[0]
                check(g[1]==-a,'watch mismatch')
                if known[g[0]]:
                    j+=1;continue
                for t in range(2,len(g)):
                    if not known[-g[t]]:
                        g[t],g[1]=g[1],g[t]
                        watch[g[1]].append(g)
                        w[j]=w[-1];w.pop()
                        break
                else:
                    if known[-g[0]]:return True
                    q.append(g[0]);j+=1
        return False
    for clause in axioms:add(clause)
    for j,g in enumerate(proof):
        check(all(0<abs(x)<=n for x in g),'RUP literal out of range')
        check(conflict([-a for a in g]),('RUP check failed',j,g))
        if not g:return
        add(g)
    raise ValueError('missing empty clause')
def forced(G,path):
    H=tuple(G)
    for i,j in path:
        check(0<=i<64 and 0<=j<64 and i!=j,'bad forced reply')
        b=1<<i;w=1<<j
        check((b|w)in H,'response was not forced by a pair')
        H=minimal(x&~b for x in H if not x&w)
    return pattern(H) if H else ()
def task(data,engine,only=None):
    start=time.time()
    lengths=tuple(data.get('lengths',(7,7,7,7)))
    check(lengths in ((7,7,7,7),(7,8,7,7)), 'unsupported rules')
    print('DIRECTION LENGTHS',*lengths,flush=True)
    items=data['games']
    check(len(set(tuple(g)for g in items))==len(items),'duplicate attack')
    if engine:
        steps=data.get('forced',{})
        for k,G in enumerate(items):
            check(1<=len(G) and all(0<x<2**64 for x in G),'local solver capacity')
            check(list(pattern(G))==G,'unexpected attack shape')
            F=forced(G,steps.get(str(k),[]))
            check(0<len(F)<=64,'reduced game exceeds solver capacity')
            print(len(F),120000000,*F,file=engine.stdin,flush=True)
            r=list(map(int,engine.stdout.readline().split()))
            check(len(r)==5 and r[0]==0,('local attack not certified',k,r,G))
        print('ALL LOCAL LOSSES',len(items),round(time.time()-start,2),flush=True)
    by_height=defaultdict(list)
    for val in data['cases']:
        h,s,used,proof=val
        if only is not None and h!=only:continue
        v,C,n=clauses(h,s,lengths)
        for i in used:
            check(0<=i<len(items),'attack index')
            for Q in sorted(set(placements(items[i],h))):
                if all(x in v for x in Q):C.append(tuple(-v[x]for x in Q))
        refute(C,n,proof)
        by_height[h].append(s)
        print('CHECK',h,s,len(used),len(C),len(proof),round(time.time()-start,2),flush=True)
    H=data['maxheight']
    check(type(H)==int and 1<=H<=16,'invalid height')
    for h in ([only]if only else range(1,H+1)):
        check(sorted(by_height[h])==list(range(h//2+1)),('missing offset',h))
    if only is None and engine:
        print('PASS all offsets at heights 1 through',H,'in',round(time.time()-start,2),flush=True)
    else:print('PARTIAL check')
def main():
    name=sys.argv[1]if len(sys.argv)>1 else 'rect12.json.gz'
    engine=sys.argv[2]if len(sys.argv)>2 else 'flex'
    if engine not in ('prove','flex','clauses'):raise ValueError('unknown checker')
    data=json.loads(gzip.decompress((ROOT/name).read_bytes()))
    if engine=='clauses':return task(data,None,int(sys.argv[3])if len(sys.argv)>3 else None)
    with tempfile.TemporaryDirectory()as wd:
        exe=Path(wd)/('test.exe'if os.name=='nt'else 'test')
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17','-march=native',str(ROOT/(engine+'.cpp')),'-o',str(exe)],check=True)
        p=subprocess.Popen([str(exe),'18','515'if engine=='flex'else'3','4'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        try:task(data,p)
        finally:
            p.stdin.close()
            check(p.wait()==0,'local solver terminated abnormally')
if __name__=='__main__':main()
