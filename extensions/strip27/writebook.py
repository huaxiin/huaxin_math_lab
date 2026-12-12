"""Write a sequence of explicit local cuts and legal replies for Lean.
This is an untrusted producer. The rules in Book.lean are the verifier.
"""
from pathlib import Path
from collections import defaultdict
from functools import reduce
import sys,json
from geometry import cells,load_roots,cap,ordinary,need
ROOT=Path(__file__).resolve().parent

def residual(F,B,W):
    return [g&~B for g in F if not g&W]

def tile(h):
    F=[15<<(4*y)for y in range(h)]
    F+=[sum(1<<(x+4*(y+x))for x in range(4))for y in range(h-3)]
    F+=[sum(1<<(x+4*(y+3-x))for x in range(4))for y in range(h-3)]
    F+=[sum(1<<(x+4*(y+i))for i in range(7))for x in range(4) for y in range(h-6)]
    need(sorted(F)==list(ordinary(h)),'tile')
    return F
class Book:
    def __init__(self):
        self.spec=json.loads((ROOT/'plans.json').read_text('utf8'))
        self.roots={tag:load_roots(tag) for tag in self.spec['batches']}
        self.keys=[(tag,i)for tag,R in self.roots.items()for i in range(len(R))]
        self.out=[]
        self.id={}
        self.counts=defaultdict(int)
    def idx(self,j):return len(self.out)-1-j
    def add(self,F,data):
        need(len(F)>0 and min(F)>0,'empty target')
        j=len(self.out)
        self.out.append([len(F),*F,*data])
        self.counts[data[0]]+=1
        return j
    def cut(self,F,a,b):
        occupied={}
        args=[1]
        for side,(key,d,mapping)in enumerate((a,b)):
            args.extend([self.idx(key),d])
            for i,j in mapping.items():
                need(i not in occupied,'overlap')
                occupied[i]=1+2*j+side
        return self.add(F,args+[occupied.get(i,0)for i in range(max(occupied)+1)])
    def choose(self,F,rec):
        arr=[0]*max(g.bit_length()for g in F)
        for i in cells(reduce(int.__or__,F)):
            w,j=rec[i]
            need(0<=w<256 and i!=w,'reply')
            arr[i]=256*self.idx(j)+w
        return self.add(F,[0,*arr])
    def local(self,v,ref):
        B=sum(1<<b for b,_ in v['line'])
        W=sum(1<<w for _,w in v['line'])
        if ref[0]=='cap':
            _,h,k,flip=ref
            return self.cap13,128,{k+(i^3 if flip else i):i for i in range(4*h)}
        name,j,k,n,*u=ref
        key=-1-self.keys.index((name,j))
        result={}
        for g in self.roots[name][j]:
            pos={k+(i^3 if u and u[0] else i):i for i in cells(g)if i<n}
            if all(i<4*v['h'] and not((B|W)>>i&1)for i in pos):
                result.update(pos)
        return key,n,result
    def lower(self,v):
        B=sum(1<<b for b,_ in v['line'])
        W=sum(1<<w for _,w in v['line'])
        F=residual(cap(v['h']),B,W)
        return self.cut(F,*(self.local(v,r)for r in v['pieces']))
    def compile(self):
        F=tile(27)
        for target in ('cap13','T27'):
            books=defaultdict(list)
            final={}
            for v in self.spec[target]:
                b,w=v['line'][0]
                books[v['h'],b,w].append(v)
            for (n,b,w),records in books.items():
                if len(records)==1:
                    Q=self.lower(records[0])
                else:
                    entries={}
                    for v in records:
                        x,y=v['line'][1]
                        entries[x]=(y,self.lower(v))
                    Q=self.choose(residual(cap(n),1<<b,1<<w),entries)
                if target=='cap13':
                    final[b]=(w,Q)
                    continue
                for flag in range(4):
                    def coord(i,bottom=True):
                        x,t=i%4,i//4
                        y=n-1-t if bottom else n+t
                        if flag&1:x=3-x
                        if flag&2:y=26-y
                        return x+4*y
                    i=coord(b);j=coord(w)
                    if i in final:continue
                    A=(Q,128,{coord(k):k for k in range(4*n)if k!=b and k!=w})
                    E=(self.cap13,128,{coord(k,False):k for k in range(4*(27-n))})
                    R=self.cut(residual(F,1<<i,1<<j),A,E)
                    final[i]=(j,R)
            if target=='cap13':
                self.cap13=self.choose(cap(13),final)
            else:
                self.choose(F,final)
        return self
    def data(self):return ''.join(' '.join(map(str,r))+'\n' for r in self.out)
    def statement(self):
        parts=' ++\n  '.join('input (include_str "'+name+'.goals")' for name in self.roots)
        return '''import Plane

namespace StripBook
def bases : List Family :=
  '''+parts+'''

def proofLines : List (List Nat) := readLines (include_str "cuts.dat")

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

theorem certified : valid (normalize (tile 27)) bases proofLines = true := by
  native_decide

theorem number : bases.length = '''+str(len(self.keys))+''' := by native_decide

theorem finite27 (localGames : All bases) : Wins (tile 27) :=
  raw_of_normalized (sound certified localGames)

/-- This implication is conditional precisely on the finite component games.
    Their strategies are checked separately by the C++ certificate readers. -/
theorem ordinary27 (localGames : All bases) : RealDefense :=
  finish (finite27 localGames)

#print axioms certified
#print axioms ordinary27
end StripBook
'''
def main(save=False):
    o=Book().compile()
    for file,contents in [('cuts.dat',o.data()),('Witness.lean',o.statement())]:
        if save:(ROOT/file).write_bytes(contents.encode('ascii'))
        need((ROOT/file).read_text(encoding='ascii')==contents,'Lean data differs '+file)
    print('PASS',len(o.keys),'components,',o.counts[1],'cuts,',o.counts[0],'opening rules',flush=True)
if __name__=='__main__':main('--save' in sys.argv)

