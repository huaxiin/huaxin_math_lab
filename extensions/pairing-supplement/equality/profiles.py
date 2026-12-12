"""Second count using row-by-row diagonal profiles, without the
49-target separation or the target-order masks of count.py.
Only equality words containing at least one L are of interest."""
from itertools import product
from functools import lru_cache
from collections import Counter,defaultdict
from count import coeffs
if not __debug__:raise SystemExit('Run with assertions enabled')
S='.13.02.'
X='b.3.02.1d.'
Y='a.2.13.0c.'
T='.02.13.'
L=X+T+Y+S
def bits(c,o='0'):
    return 1<<(ord(c)-ord(o)) if o<=c<=chr(ord(o)+3) else 0
def row(word,j):
    w=bits(word[j])
    f=w | bits(word[(j-1)%len(word)],'a') | bits(word[j],'a')
    return w,f
@lru_cache(None)
def extensions(state,w,f):
    # s_{d,i} after i previous cells of the diagonal, -1 = hit by white, else endpoints
    a,b=state[:3],state[3:]
    p=[0,*a];q=[*b[::-1],0]
    targets=[]
    for x in range(4):
        if w>>x&1:
            if p[x]!=0 or q[x]!=0:return ()
            p[x]=q[x]=-1
        if f>>x&1:targets.append([0]);continue
        t=[1] # possible black
        if not w:t.append(2)
        if p[x] in [0,1]:t.append(3)
        if q[x] in [0,1]:t.append(4)
        targets.append(t)
    result=Counter()
    for r in product(*targets):
        if r.count(2)!=(0 if w else 2):continue
        if p[3]+(r[3]==3) not in [-1,2] or q[0]+(r[0]==4) not in [-1,2]:continue
        new=tuple(p[x]+(r[x]==3) for x in range(3))+tuple(q[x]+(r[x]==4) for x in [3,2,1])
        black=sum(1<<x for x in range(4) if r[x]==1)
        result[new,black]+=1
    return tuple((s,m,n) for (s,m),n in result.items())
def profiles(word,j):
    def active(d,k):
        return not any(word[(j-k+r)%len(word)]==str(r if d==0 else 3-r) for r in range(k))
    return list(product(*[(range(min(k,2)+1) if active(d,k) else (-1,)) for d in range(2) for k in range(1,4)]))
@lru_cache(None)
def prop(word,state):
    k=Counter({state:1})
    for j in range(len(word)):
        l=Counter()
        for s,c in k.items():
            for t,b,n in extensions(s,*row(word,j)):l[t]+=c*n
        k=l
    return k
def matrices():
    starts=profiles(S,0)
    trans={w:{s:prop(w,s) for s in starts} for w in [S,L]}
    sub=set(starts)
    while True:
        old=sub
        u={t for w in [S,L] for s in sub for t in trans[w][s]}
        sub={s for s in sub & u if any(t in sub for w in [S,L] for t in trans[w][s])}
        if sub==old:break
    sub=sorted(sub)
    return sub,[[[trans[w][s][t] for t in sub] for s in sub] for w in [S,L]]
def trim(word,starts,ends):
    h=[set(starts)]
    for j in range(len(word)):
        h.append({t for s in h[-1] for t,b,n in extensions(s,*row(word,j))})
    h[-1]&=set(ends)
    for j in reversed(range(len(word))):
        h[j]={s for s in h[j] if any(t in h[j+1] for t,b,n in extensions(s,*row(word,j)))}
    return h
def allowed(word,states):
    h=trim(word,states,states)
    return [{s:[(t,b,n) for t,b,n in extensions(s,*row(word,j)) if t in h[j+1]] for s in h[j]} for j in range(len(word))]
def process(pre,s,mode,T):
    a=Counter({s:1})
    for block,start,end in pre:
        for j in range(start,end):
            b=Counter()
            for u,count in a.items():
                if mode:
                    groups=defaultdict(set)
                    for v in u:
                        for t,mask,n in T[block][j].get(v,[]):groups[mask].add(t)
                    for tt in groups.values():b[frozenset(tt)]+=count
                else:
                    for t,mask,n in T[block][j].get(u,[]):b[t]+=count*n
            a=b
    return a
def makemat(mode):
    core,ms=matrices()
    T={word:allowed(word,core) for word in [S,L]}
    gate,=T[L][4].keys()
    st=frozenset([gate]) if mode else gate
    first=process([(L,4,len(L))],st,mode,T)
    keys=list(first)
    row={}
    last={}
    for v in keys:
        r=row[v]=process([(S,0,len(S))],v,mode,T)
        last[v]=process([(L,0,4)],v,mode,T)[st]
        keys.extend(t for t in r if t not in keys)
    assert len(core)==11 and gate==(0,0,1,0,-1,0)
    return keys,first,row,last
def main():
    for project,name in [(False,'T'),(True,'B')]:
        keys,u,rows,v=makemat(project)
        cur=u.copy()
        assert len(keys)==(13 if project else 11)
        for answer in coeffs(name,len(keys)+3):
            assert sum(c*v[k] for k,c in cur.items())==answer
            nxt=Counter()
            for k,c in cur.items():
                for t,a in rows[k].items():nxt[t]+=c*a
            cur=nxt
        print('independent row transfer',name,'states',len(keys))
    print('PASS: second transfer agrees with both rational series.')
if __name__=='__main__':main()

