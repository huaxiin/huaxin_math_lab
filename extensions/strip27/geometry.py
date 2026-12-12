"""Geometry and opening-tree checker. No search, no third-party libraries.
Coordinates are x+4*t. An h-row end block starts at t=0, facing the cut.
For the main board t=0 in a lower block is the actual row h-1.
"""
from pathlib import Path
from collections import Counter,defaultdict
from functools import lru_cache,reduce
from itertools import product
import json
ROOT=Path(__file__).resolve().parent

def need(test,reason):
    if not test:raise ValueError(reason)
def cells(v):
    while v:
        u=v&-v
        yield u.bit_length()-1
        v-=u
def mask(points):
    return sum(1<<(x+4*t)for x,t in points)
@lru_cache(None)
def ordinary(h):
    goals=set()
    for x,t in product(range(4),range(h)):
        for dx,dt,length in ((0,1,7),(1,0,4),(1,1,4),(1,-1,4)):
            pts=[(x+dx*i,t+dt*i)for i in range(length)]
            if all(0<=a<4 and 0<=b<h for a,b in pts):goals.add(mask(pts))
    return tuple(sorted(goals))
@lru_cache(None)
def cap(h,flip=False):
    need(4<=h<=27,'invalid cap height')
    F=set(ordinary(h))
    for x in range(4):F.add(mask((x,t)for t in range(4)))
    for u in [((1,0),(0,1)),((2,0),(1,1),(0,2)),((1,0),(2,1),(3,2))]:
        F.add(mask((3-x if flip else x,t)for x,t in u))
    return tuple(sorted(F))
def contract(tag,idx,offset,real):return [tag,idx,offset,real]
def include(f,g):
    return any(e&g==e for e in f)
@lru_cache(None)
def joined(h):
    def reflect(e):
        return sum(1<<((i%4)+4*(h-1-i//4))for i in cells(e))
    top=tuple(e<<(4*h)for e in cap(27-h))
    bottom=tuple(reflect(e) for e in cap(h))
    need(len(ordinary(27))==159,'ordinary goal count')
    for g in ordinary(27):
        need(include(top+bottom,g),('failed seam',h,g))
    return len(top),len(bottom)
def realmove(h,b):
    x,t=b%4,b//4
    return x,h-1-t
def orbit(h,b):
    x,y=realmove(h,b)
    return {(a,t)for a in (x,3-x)for t in (y,26-y)}

def load_roots(name):
    out=[]
    for row in (ROOT/(name+'.goals')).read_text('ascii').splitlines():
        n,*f=map(int,row.split())
        need(1<=n<=120 and n==len(set(f))==len(f),'invalid goal count / duplicate')
        need(all(2<=g.bit_count()<=7 and g>0 and g.bit_length()<=64 for g in f),'invalid local goal')
        out.append(f)
    need(out,'empty proof')
    return out
class BoardAudit:
    def __init__(self,roots):
        self.roots=roots
        self.used=set()
        self.stats=Counter()
    def resolve(self,h,reference,history):
        if reference[0]=='cap':
            _,height,offset,mirror=reference
            need(4<=height<=13 and 0<=offset<=4*h-4*height and type(mirror)is bool,'cap range')
            return [t<<offset for t in cap(height,mirror)]
        tag,idx,offset,n,*tail=reference
        need(len(tail)<=1 and (not tail or type(tail[0])is bool),'invalid orientation')
        if tail:
            # Restrict a previously defended game to some of its goals.
            # Real row offset, optional horizontal reflection, one dummy.
            need(tag in self.roots and 0<=idx<len(self.roots[tag]),'unknown restriction')
            need(1<=n<=64 and n%4==offset%4==0 and 0<=offset<4*h,'bad restriction')
            self.used.add((tag,idx))
            targets=[]
            for g in self.roots[tag][idx]:
                low=g&((1<<n)-1)
                local=sum(1<<((i^3 if tail[0] else i)+offset)for i in cells(low))
                if local.bit_length()>4*h or local&history:continue
                targets.append(local|((g>>n)<<(4*h)))
            need(targets,'empty restriction')
            return targets
        need(tag in self.roots and 0<=idx<len(self.roots[tag]),('missing proof',tag,idx))
        need(0<=offset<=4*h and 1<=n<=min(64,4*h-offset),'bad injection')
        self.used.add((tag,idx))
        def inject(z):
            return ((z&((1<<n)-1))<<offset)|((z>>n)<<(4*h))
        return [inject(e)for e in self.roots[tag][idx]]
    def leaf(self,rule,top=False):
        h=rule['h'];line=rule['line']
        need(isinstance(h,int)and(14<=h<=17 if top else h==13),'height')
        if top:joined(h)
        need(len(line) in (1,2),'bad prefix length')
        F=cap(h)
        B=W=0
        for b,w in line:
            need(type(b)is int and type(w)is int and 0<=b<4*h and 0<=w<4*h and b!=w,'bad move')
            need(not((B|W)&((1<<b)|(1<<w))),'occupied cell')
            B|=1<<b
            need(not include(F,B),'loss before split')
            W|=1<<w
        hard=[]
        ends=[]
        used=B|W
        zone=(1<<(4*h))-1
        for ref in rule['pieces']:
            need(top or ref[0]!='cap','circular cap citation')
            local=self.resolve(h,ref,B|W)
            real=reduce(int.__or__,local,0)&zone
            need(not(real&used),('overlap with history or another piece',line,ref))
            used|=real
            ports={}
            for g in local:
                d=g>>(4*h);r=g&zone
                if d:
                    need(d==1 and r,'invalid one-port contract')
                    ports.setdefault(d,[]).append(r)
                else:hard.append(r)
            ends.append(ports)
        need(len(ends)==2,'piece count')
        links=[u|v for u in ends[0].get(1,[]) for v in ends[1].get(1,[])]
        tally=[0]*3
        for g in F:
            if g&W:tally[0]+=1
            elif include(hard,g&~B):tally[1]+=1
            elif include(links,g&~B):tally[2]+=1
            else:raise ValueError(('uncovered target',h,line,tuple(cells(g))))
        self.stats['positions']+=1
        self.stats['links']+=len(links)
        self.stats['linked goals']+=tally[2]
        self.stats['goals']+=len(F)
        return tally
    def cap13(self,rules,full=True):
        options=defaultdict(list)
        for v in rules:
            self.leaf(v)
            options[v['line'][0][0]].append(v['line'])
        seen=set()
        for b,entries in options.items():
            need(len({e[0][1]for e in entries})==1,('anticipating white move',b))
            if any(len(e)==1 for e in entries):
                need(len(entries)==1,('duplicate rule',b))
                seen.add(b);continue
            nxt={e[1][0]for e in entries}
            need(len(entries)==len(nxt),'duplicate continuation')
            if nxt==set(range(52))-set(entries[0][0]):seen.add(b)
        lack=set(range(52))-seen
        if full:need(not lack,('C13 openings not covered',sorted(lack)))
        return sorted(lack)
    def strip(self,rules,full=True):
        seen=set()
        books=defaultdict(list)
        for v in rules:
            self.leaf(v,True)
            h=v['h'];b,w=v['line'][0]
            books[h,b,w].append(v['line'])
        for (h,b,w),entries in books.items():
            if any(len(e)==1 for e in entries):need(len(entries)==1,'ambiguous rule')
            else:
                bs=[e[1][0] for e in entries]
                need(len(set(bs))==len(bs),'repeated second move')
                need(set(bs)==set(range(4*h))-{b,w},('incomplete second move book',h,b,w))
            g=orbit(h,b)
            need(not g&seen,('duplicate reflection class',h,b))
            seen.update(g)
        lack=set(product(range(4),range(27)))-seen
        if full:
            need(len(books)==28 and not lack,('T27 missing openings',sorted(lack)))
            for x,y in product(range(4),range(21)):
                v=mask((x,y+i)for i in range(7))
                need(v in ordinary(27),'vertical seven')
            # Four offsets suffice for arbitrary integer columns. Either
            # slope is allowed, and all admissible starting rows are used.
            for a,y,d in product(range(4),range(27),(-1,0,1)):
                if not 0<=y+6*d<27:continue
                j=(-a)%4
                need(0<=j<=3 and j+3<=6,'full four-column tile missing')
                g=mask((x,y+(j+x)*d)for x in range(4))
                need(g in ordinary(27),'tile does not protect this seven')
        return sorted({(min(x,3-x),min(y,26-y)) for x,y in lack})
    def check_uses(self):
        all_roots={(tag,i)for tag,roots in self.roots.items()for i in range(len(roots))}
        need(self.used==all_roots,('unused certificates',sorted(all_roots-self.used)[:10]))
def geometry(directory=ROOT):
    spec=json.loads((directory/'plans.json').read_text('utf-8'))
    test=BoardAudit({tag:load_roots(tag)for tag in spec['batches']})
    test.cap13(spec['cap13'])
    print('PASS C13, 52 initial moves, all legal continuations through the split.',dict(test.stats),flush=True)
    test.stats.clear()
    test.strip(spec['T27'])
    print('PASS T27, 159 targets, 28 classes covering 108 squares, four column offsets.',dict(test.stats),flush=True)
    test.check_uses()
    return spec
if __name__=='__main__':geometry()

