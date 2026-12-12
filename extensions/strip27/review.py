"""Second geometry audit. No imports from the mask-based audit.
All game cells after decoding are ordinary pairs (column,row)."""
from pathlib import Path
from itertools import product
from functools import cache
from collections import Counter,defaultdict
import csv,io,json,sys
HERE=Path(__file__).resolve().parent
def ensure(ok,msg):
    if not ok:raise ValueError(msg)
def xy(i):return i%4,i//4
def line(x,y,dx,dy,r):return frozenset((x+j*dx,y+j*dy)for j in range(r))
def transform(edge,mapping):return frozenset(mapping(x,y)for x,y in edge)
@cache
def usual(n):
    g=[line(0,y,1,0,4) for y in range(n)]
    g+=[line(0,y,1,1,4)for y in range(n-3)]
    g+=[line(3,y,-1,1,4)for y in range(n-3)]
    g+=[line(x,y,0,1,7)for x in range(4)for y in range(n-6)]
    return frozenset(g)
@cache
def end(n):
    extra=[line(x,0,0,1,4) for x in range(4)]
    extra.extend([line(2,0,-1,1,3),line(1,0,1,1,3),line(1,0,-1,1,2)])
    return usual(n)|frozenset(extra)
def snap(f,x,y):return (3-x if f&1 else x,26-y if f&2 else y)
def external(n):return [transform(g,lambda x,y:(x,n+y))for g in end(27-n)]
@cache
def local(name):
    es=[]
    for row in (HERE/(name+'.goals')).read_text(encoding='ascii').splitlines():
        length,*vals=map(int,row.split())
        decoded=[frozenset(i for i in range(64)if (v//(2**i))%2) for v in vals]
        ensure(length==len(set(decoded))==len(vals) and all(vals) and min(vals)>0 and max(vals)<2**64,'invalid family')
        es.append(decoded)
    return es
def piece(ref,n,taken):
    if ref[0]=='cap':
        _,r,k,f=ref
        ensure(4<=r<=13 and k%4==0 and k//4+r<=n,'invalid trusted restriction')
        return [transform(g,lambda x,y:(3-x if f else x,k//4+y)) for g in end(r)],[]
    name,index,k,border,*option=ref
    ensure(k%4==0 and border%4==0 and len(option)<=1,'non-row map')
    def mapped(i):
        x,y=xy(i)
        if option and option[0]:x=3-x
        return (x,k//4+y)
    hard=[];soft=[]
    for g in local(name)[index]:
        ensure(2<=len(g)<=7 and max(g)<=border,'bad shape')
        t=frozenset(mapped(i) for i in g if i!=border)
        if any(y<0 or y>=n for x,y in t)or t&taken:
            ensure(option,'restriction not announced')
            continue
        (soft if border in g else hard).append(t)
    return hard,soft
def tails(record,isstrip):
    n=record['h']
    seq=record['line']
    black=frozenset(xy(i)for i,_ in seq)
    white=frozenset(xy(i)for _,i in seq)
    used=black|white
    ensure(len(used)==2*len(seq) and all(0<=y<n for x,y in used),'illegal sequence')
    A,B=record['pieces']
    if not isstrip:ensure(n==13 and 'cap' not in (A[0],B[0]),'circular claim')
    a,b=piece(A,n,used)
    c,d=piece(B,n,used)
    left=frozenset().union(*(a+b));right=frozenset().union(*(c+d))
    ensure(not left&right and not used&(left|right),'overlapping games')
    terms=set(a+c)|{s|t for s,t in product(b,d)}
    ensure(all(t and t.isdisjoint(used) for t in terms),'unavailable goal')
    for f in end(n):
        ensure(f&white or any(g<=f-black for g in terms),('unhandled end goal',seq,f))
    return terms
def books(data,isstrip):
    target=set(range(108 if isstrip else 52))
    seen={}
    variants=defaultdict(list)
    cases=[]
    for a in data:
        n=a['h'];b,w=a['line'][0]
        variants[n,b,w].append(a)
    total=0;label=0
    for (n,b,w),records in variants.items():
        label+=1
        if isstrip:ensure(14<=n<=17,'bad strip split')
        seqs=[v['line'] for v in records]
        if all(len(s)==2 for s in seqs):
            ensure(len(records)==4*n-2 and {s[1][0]for s in seqs}==set(range(4*n))-{b,w},'bad second level')
        else:ensure(len(records)==len(seqs[0])==1,'inconsistent first response')
        for f in range(4 if isstrip else 1):
            def actual(x,y):return snap(f,x,n-1-y) if isstrip else (x,y)
            B=actual(*xy(b));W=actual(*xy(w));id=B[0]+4*B[1]
            if id in seen:
                ensure(seen[id]==(n,b,w),'overlapping first-move orbits')
                continue
            seen[id]=(n,b,w)
            cases.append([*B,*W,n,4*n-2 if len(records)>1 else 0])
            for v in records:
                terms=tails(v,isstrip)
                blocked={actual(*xy(j))for i,j in v['line']}
                targets={transform(g,actual) for g in terms}
                if isstrip:targets.update(transform(g,lambda x,y:snap(f,x,y))for g in external(n))
                for g in (usual(27) if isstrip else end(n)):
                    if g&blocked:continue
                    ensure(any(t<=g for t in targets),('unprotected physical target',B,g))
                total+=1
    ensure(set(seen)==target,'opening coverage')
    print('PASS',('T27' if isstrip else 'C13'),'classes',label,'squares',len(seen),'local histories after reflection',total,flush=True)
    return cases
def main(save=False):
    plan=json.loads((HERE/'plans.json').read_text(encoding='utf8'))
    books(plan['cap13'],False)
    rows=books(plan['T27'],True)
    buf=io.StringIO()
    w=csv.writer(buf,lineterminator='\n')
    w.writerow(['Black_x','Black_y','White_x','White_y','height_toward_nearer_edge','possible_second_moves_in_that_part_if_needed'])
    w.writerows(sorted(rows,key=lambda z:(z[1],z[0])))
    name=HERE/'openings.csv'
    if save:name.write_bytes(buf.getvalue().encode('ascii'))
    ensure(name.read_text(encoding='ascii')==buf.getvalue(),'opening table differs')
    counts=Counter()
    for a,y,s in product(range(-4,0),range(27),[0,1,-1,2]):
        d=(1,s) if s!=2 else (0,1)
        if not 0<=y+d[1]*6<27:continue
        segment=line(a,y,*d,7)
        ok=False
        for start in [-4,0,4]:
            inside={(x-start,t)for x,t in segment if start<=x<start+4}
            if any(g<=inside for g in usual(27)):ok=True
        ensure(ok,('uncovered seven',segment))
        counts[s]+=1
    ensure(counts==Counter({0:108,1:84,-1:84,2:84}),'wrong count')
    print('PASS, all 360 translations of sevens and the first-response table',flush=True)
if __name__=='__main__':main('--save' in sys.argv)

