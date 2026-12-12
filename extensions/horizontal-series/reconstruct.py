"""Optional reconstruction of the recurrence certificates (requires g++)."""
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from outer import alphabet,build,lump
from algebra import verify,CASES
ROOT=Path(__file__).resolve().parent

def reconstruct(L,exe):
    M=lump(build(alphabet(8,L))[1])
    n=len(M)
    records=[str(n)+' '+str(sum(map(len,M)))]
    for i,r in enumerate(M):
        for j,v in r.items():records.append(f'{i} {j} {v}')
    data=('\n'.join(records)+'\n').encode()
    count=310 if n>200 else 65
    run=subprocess.run([exe,str(count)],input=data,stdout=subprocess.PIPE,check=True)
    # Modular linear complexity can drop. Ignore all smaller degrees.
    answers=[list(map(int,line.split())) for line in run.stdout.splitlines()]
    d=max(a[1] for a in answers)
    c=[0]*(d+1)
    mod=1
    for p,l,*a in answers:
        if l!=d:continue
        assert len(a)==d+1
        inv=pow(mod,-1,p)
        next_mod=mod*p
        for j,y in enumerate(a):
            w=c[j]+(y-c[j])*inv%p*mod
            c[j]=w-next_mod if 2*w>next_mod else w
        mod=next_mod
    while c[-1]==0:c.pop()
    verify(L,c)
    return c

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    with TemporaryDirectory(prefix='ordinary-transfer-') as tmp:
        exe=Path(tmp)/('recover.exe' if os.name=='nt' else 'recover')
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3',ROOT/'recover.cpp','-o',exe],check=True)
        obj={str(i):reconstruct(i,exe) for i in CASES}
    assert obj==json.loads((ROOT/'polynomials.json').read_text(encoding='utf8'))
    print('PASS reconstructed all seven polynomials')
if __name__=='__main__':main()

