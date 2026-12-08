"""Verify the seven/eight row interfaces in every possible three-block neighborhood."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,subprocess,shutil,sys
HERE=Path(__file__).parent.resolve()
sys.path.insert(0,str(HERE/'period8'))
from verify_period8 import local_goals

def targets(prev,n,following):
    # Only these four possible marks are within the three-block neighborhood.
    seams=(-prev,0,n,n+following); forbidden={(1,s) for s in seams}
    out=set()
    for a in range(-6,n+6):
        goals=[(s,frozenset((x,a+s*x) for x in range(4))) for s in (-1,0,1)]
        goals.extend((None,frozenset((x,a+t) for t in range(7))) for x in range(4))
        for slope,g in goals:
            if g&forbidden or not any(0<=y<n for _,y in g):continue
            pieces=[frozenset((x,y) for x,y in g if lo<=y<hi) for lo,hi in zip(seams,seams[1:])]
            largest=max(map(len,pieces));owners=[i for i,part in enumerate(pieces) if len(part)==largest]
            chosen=owners[-1] if slope==1 else owners[0]
            if chosen==1:out.add(pieces[1])
    return out

def check():
    patterns={n:targets(n,n,n) for n in (7,8)}
    if patterns[8]!=local_goals(1,0):raise ValueError('eight-row geometry differs from certificate')
    for p,n,q in product((7,8),repeat=3):
        if targets(p,n,q)!=patterns[n]:raise ValueError('mixed boundary mismatch')
    with TemporaryDirectory() as td:
        tmp=Path(td);exe=tmp/('seven.exe' if sys.platform=='win32' else 'seven')
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'period7/check_local.cpp'),'-o',str(exe)],check=True)
        with gzip.open(HERE/'period7/period7.cert.gz','rb') as z,(tmp/'proof').open('wb') as output:shutil.copyfileobj(z,output)
        masks=' '.join(str(m) for m in sorted(sum(1<<(4*y+x) for x,y in g) for g in patterns[7]))
        output=subprocess.run([str(exe),str(tmp/'proof')],input=masks,text=True,capture_output=True,check=True).stdout
        if '98368 proof nodes' not in output:raise ValueError(output)
    print('All eight (previous, current, next) length triples preserve the certified geometry.')
    print(output.strip())
    n=168;holes=n*n//32
    segments=2*n*(n-6)+2*(n-6)**2
    lower=segments-28*holes;capacity=6*((n*n-holes)//2)
    if lower-capacity!=198:raise ValueError('square count')
    print(f'Aligned plane square: {holes} forbidden cells, >= {lower} attainable lines, capacity <= {capacity}.')
if __name__=='__main__':check()

