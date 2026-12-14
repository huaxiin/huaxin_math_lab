"""Reproduce the two/three cut comparison from coordinates and exact minimax.
No precomputed positions or cut tables. Python 3.10+ and GNU g++.
"""
from itertools import product
from functools import cache
from pathlib import Path
from collections import Counter
import sys, os, time, tempfile, subprocess
from bridge_check import minimal
ROOT=Path(__file__).resolve().parent

def rows(lo,hi):
    for d in (0,1,-1):
        for y in range(lo,hi+1):
            if lo<=y+3*d<=hi: yield tuple((x,y+x*d) for x in range(4))
    for x in range(4):
        for y in range(lo,hi-5):yield tuple((x,y+j) for j in range(7))

def bit(x,y):
    return 1 << (4*y+x)
def atom(x,y):return bit(x,abs(y))
def encode(L):return sum(atom(x,y) for x,y in L)
def block(n):
    return tuple(encode(L)for L in rows(1,n))
def flip(x,h):
    return sum(((x>>(4*j))&15)<<(4*(h+1-j)) for j in range(h+2))
def simpler(P,Q):
    """Every demand from P contains a demand from Q."""
    return all(any(y&x==y for y in Q)for x in P)
def reduce_pairs(pairs):
    ans=[]
    def wt(k):
        x,y=k
        return (len(x)+len(y),-sum(g.bit_count()for g in x+y),k)
    for a,b in sorted(set(pairs),key=wt):
        if any(simpler(x,a)and simpler(y,b)for x,y in ans):continue
        ans=[(x,y)for x,y in ans if not(simpler(a,x)and simpler(b,y))]
        ans.append((a,b))
    return ans
def required(n,m,w,z,b=1):
    # Split row 0 with Black at b, White at w, free columns in z go upward.
    live=15^(1<<b)^(1<<w)
    assert 0<=z<=15 and not z&~live
    clan={}
    for L in rows(-n,m):
        if not any(y==0 for _,y in L)or (w,0)in L:continue
        where=[0,0]
        for x,y in L:
            if (x,y)==(b,0):continue
            i=int(y>0 or (y==0 and z>>x&1))
            where[i]|=atom(x,y)
        assert max(g.bit_count()for g in where)>=2
        # Process verticals in a column together, all other lines one by one.
        key=L[0][0] if len(L)==7 else L
        clan.setdefault(key,[]).append(tuple(where))
    # For each target at least one local fragment must be protected.
    families=[((),())]
    for clauses in clan.values():
        alt=[((),())]
        for p,q in clauses:
            new=[]
            for x,y in alt:
                if p.bit_count()>=2:new.append((minimal(x+(p,)),y))
                if q.bit_count()>=2:new.append((x,minimal(y+(q,))))
            alt=reduce_pairs(new)
        families=[(minimal(a+x),minimal(b0+y))for a,b0 in families for x,y in alt]
    return families
def moves(n,m,b=1):
    for w in range(4):
        if w==b:continue
        free=15^(1<<b)^(1<<w)
        for z in range(16):
            if z&~free:continue
            for a,c in required(n,m,w,z,b):
                yield (w,z),(free^z,a),(z,c)
def filter_min(T):
    return sorted(p for p in T if not any(
        q!=p and q[0]==p[0] and simpler(q[1],p[1])for q in T))
def signature(p):
    u,v=p
    return str(u)+'/'+','.join(format(x,'x')for x in v)
def calc(test,gap=6,outer=5,b=1):
    base=block(gap)
    @cache
    def at_end(a):
        return test(minimal(block(outer)+tuple(
            g for g in a[1] if g.bit_length()<=4*(outer+1))))
    @cache
    def exact(x,y):
        return test(minimal(base+x[1]+tuple(flip(g,gap)for g in y[1])))
    def compat(x,y):return exact(*sorted((x,y)))
    # The exterior blocks have exactly outer full rows.
    facade=list(moves(outer,gap,b))
    keep=[(w,x,y)for w,x,y in facade if at_end(x)and at_end(y)]
    exposed={y for _,x,y in keep}
    weak=filter_min(exposed)
    print('end alternatives',len(facade),'surviving',len(keep),'exposed',len(exposed),'minimal',len(weak),flush=True)
    # With two split rows a pair of compatible faces suffices.
    good=[(x,y)for x in weak for y in weak if compat(x,y)]
    print('two cuts: compatible ordered minimal pairs',len(good),flush=True)
    if good:
        x,y=good[0]
        for p in (x,y):
            w,z=next(wz for wz,a,c in keep if c==p)
            print('inward face','w',w,'inward columns',[j for j in range(4)if z>>j&1],signature(p),flush=True)
    # Three split rows. Both faces of the middle split must work.
    options=list(moves(gap,gap,b))
    candidates=[(w,x,y)for w,x,y in options if at_end(x)and at_end(y)]
    span={z for _,x,y in candidates for z in (x,y)}
    viable={x for x,_ in good}
    # Discarding a weak restriction is safe only after testing all minimal
    # opponents. Non-minimal survivors are rechecked on their actual demands.
    @cache
    def works(p):
        if not any(u==p[0]and simpler(k,p[1])for u,k in viable): return False
        return any(compat(p,w)for w in sorted(viable))
    feasible={p for p in span if works(p)}
    triples=[(w,x,y)for w,x,y in candidates if x in feasible and y in feasible]
    print('middle alternatives',len(options),'surviving',len(candidates),
          'sides',len(span),'usable sides',len(feasible),'three cuts',len(triples),flush=True)
    print('distinct end tests',at_end.cache_info().currsize,'gap tests',exact.cache_info().currsize,flush=True)
    if (gap,outer,b) in ((6,5,1),(6,2,1)): assert good and not triples
    if (gap,outer,b)==(6,1,1):assert triples
    if triples:
        (w,z),x,y=triples[0]
        left=next(obj for obj in keep if obj[2] in viable and compat(x,obj[2]))
        right=next(obj for obj in keep if obj[2] in viable and compat(y,obj[2]))
        picks=(left,triples[0],((right[0][0],right[1][0]),right[2],right[1]))
        verify_geometry(picks,gap,outer,b,test)
        for (j,a),lo,up in picks:
            print('three-cut example',j,a,signature(lo),signature(up),flush=True)
    return len(good),len(triples)
def verify_geometry(picks,gap,outer,b,test):
    # Directly cover every surviving target in absolute board coordinates.
    seam=[outer+(gap+1)*j for j in range(len(picks))]
    last=seam[-1]+outer
    hits={bit(b,r) for r in seam}
    drops={bit(p[0][0],r) for p,r in zip(picks,seam)}
    goals=[];allocated=0
    for j,(first,final)in enumerate(zip([-1]+seam,seam+[last+1])):
        h=final-first-1
        e=picks[j-1][2]if j else (0,())
        f=picks[j][1]if j<len(picks)else(0,())
        G=minimal(block(h)+e[1]+tuple(flip(g,h)for g in f[1]))
        assert test(G)
        z=e[0]|(f[0]<<(4*(h+1)))|sum(15<<(4*k)for k in range(1,h+1))
        assert all(g&~z==0 for g in G)
        def place(a):return a<<(4*first)if first>=0 else a>>4
        assert not allocated&place(z)
        allocated|=place(z)
        goals.extend(place(g)for g in G)
    assert allocated^sum(hits|drops)==(1<<(4*(last+1)))-1
    for L in rows(0,last):
        S={bit(x,y)for x,y in L}
        if S&drops:continue
        m=sum(S-hits)
        assert any(g&m==g for g in goals)

def main():
    if not __debug__:raise ValueError('Run without -O')
    rep=(sys.argv[1:2]or ['flex'])[0]
    if rep not in ('prove','flex'):raise ValueError('use prove or flex')
    with tempfile.TemporaryDirectory()as wd:
        exe=Path(wd)/('test.exe'if os.name=='nt'else'test')
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native',str(ROOT/(rep+'.cpp')),'-o',str(exe)],check=True)
        q=subprocess.Popen([str(exe),'17','515'if rep=='flex'else'3','4'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        total=Counter()
        def test(G):
            assert len(G)<=64 and all(0<x<2**64 for x in G)
            print(len(G),18000000,*G,file=q.stdin,flush=True)
            res=list(map(int,q.stdout.readline().split()))
            if len(res)!=5 or res[0]not in (0,1):raise RuntimeError((res,G))
            total[res[0]]+=1
            total['expansions']+=res[1]
            return bool(res[0])
        try:
            print('method',rep,flush=True)
            ans=calc(test,*map(int,sys.argv[2:]))
            print('results',*ans,'solver counts',dict(total),flush=True)
        finally:
            q.stdin.close()
            assert q.wait()==0
if __name__=='__main__':main()
