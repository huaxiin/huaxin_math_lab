from pathlib import Path
from zipfile import ZipFile
from tempfile import TemporaryDirectory
import subprocess,json,os,sys
ROOT=Path(__file__).resolve().parent
def ordinary(h):
 goals=set()
 for x in range(4):
  for y in range(h):
   for dx,dy,n in ((1,0,4),(1,1,4),(1,-1,4),(0,1,7)):
    if 0<=x+(n-1)*dx<4 and 0<=y+(n-1)*dy<h:
     goals.add(sum(1<<(4*(y+i*dy)+x+i*dx) for i in range(n)))
 return goals
def require(cond,label):
 if not cond:raise ValueError(label)
def verify(d,ex,work):
 v=json.loads((d/'data.json').read_text())
 h,a,b,w=v['h'],v['ha'],v['b'],v['w']
 require(0<=b<4*a and 0<=w<4*a and b!=w,'illegal first pair')
 A,B=v['A'],v['B'];k,q=v['clockA']; K,Q=v['clockB']
 require(all(0<g<(1<<(4*a)) for g in A) and all(0<g<(1<<(4*(h-a))) for g in B),'bad goal masks')
 def lift(g):
  return sum(1<<(4*(h-1-j//4)+j%4) for j in range(4*(h-a)) if g&(1<<j))
 family=A+[lift(g) for g in B]
 require(all(g&(1<<w) or any((f&g)==f for f in family) for g in ordinary(h)),'a seam target escapes')
 nodes=edges=files=0
 for tag,gs,he,kk,qq in [('a',A,a,k,q),('b',B,h-a,K,Q)]:
  paths=sorted(d.glob(tag+'*.cert'))
  gp=work/('family'+tag+'.txt');gp.write_text(' '.join(map(str,gs)))
  run=subprocess.run([str(ex),str(gp),*map(str,paths)],capture_output=True,text=True,check=True)
  rs=[list(map(int,line.split())) for line in run.stdout.splitlines()]
  require(len(rs)==len(paths) and all(row[:3]==[he,kk,qq] for row in rs),'header clock or geometry mismatch')
  if tag=='a':require(len(rs)==1 and rs[0][3:5]==[b,w],'first response not fixed')
  else:require(sorted(row[3] for row in rs)==list(range(4*he)),'missing second cap opening')
  nodes+=sum(row[-2] for row in rs);edges+=sum(row[-1] for row in rs);files+=len(rs)
 covered={4*yy+xx for yy in (b//4,h-1-b//4) for xx in (b%4,3-b%4)}
 return h,max(k+Q,q+K),covered,files,nodes,edges
def replay(height):
 case = ROOT / f'h{height}'
 with TemporaryDirectory() as td:
  wd=Path(td);ex=wd/('check.exe' if os.name=='nt' else 'check')
  subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'replay_guard.cpp'),'-o',str(ex)],check=True)
  with ZipFile(case/'trees.zip') as z:z.extractall(wd)
  c={};tot=[0,0,0]
  for conf in sorted(wd.glob('*/data.json')):
   h,u,s,*cnt=verify(conf.parent,ex,wd)
   c.setdefault((h,u),set()).update(s);tot=[a+b for a,b in zip(tot,cnt)]
  target=json.loads((case/'expected.json').read_text())
  require(len(target)==1 and target[0][0]==height,'incorrect height')
  for h,cut,expect in target:
   actual=set().union(*(s for (hh,u),s in c.items() if hh==h and u<=cut))
   require(sorted(actual)==expect,'incorrect claimed opening cover')
   print(f'h={h}: {len(actual)}/{4*h} first moves have deadline <= {cut}; uncovered:', sorted(set(range(4*h))-actual))
  print('Replayed trees, decision nodes and black branches:', *tot)
  return actual

if __name__=='__main__':
 if len(sys.argv)!=2 or sys.argv[1] not in ('13','14','15'):
  raise SystemExit('Usage: python verify_guard.py {13,14,15}')
 replay(int(sys.argv[1]))
