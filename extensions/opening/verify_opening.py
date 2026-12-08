"""Independently replay the local strategy certificates and test both critical squares."""
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,subprocess,shutil,sys
from geometry import HERE,geometry,verified_inputs

def verify_four(exe):
    jobs=[];expected=[]
    for a,b1,w1,escape in ((10,13,14,7),(13,1,2,11)):
        groups=geometry(27,a,4,1,1)[1]
        gs=[sum(1<<(4*(y-a)+x) for x,y in g) for g in groups]
        for b2 in range(16):
            if b2 in (b1,w1):continue
            black=(1<<b1)|(1<<b2)
            replies=[escape] if b2!=escape else [v for v in range(16) if v not in (b1,w1,b2)]
            for w2 in replies:
                white=(1<<w1)|(1<<w2)
                if any(e&~black==0 for e in gs):
                    if b2!=escape:raise ValueError('black already won')
                    continue
                expected.append(int(b2!=escape))
                jobs.append(' '.join(map(str,[16,black,white,len(gs),*gs])))
    result=subprocess.run([str(exe)],input='\n'.join(jobs)+'\n',text=True,capture_output=True,check=True)
    ans=[list(map(int,line.split())) for line in result.stdout.splitlines()]
    if [a for a,count in ans]!=expected:raise ValueError('four-row exception mismatch')
    print(f'Both four-row cuts verified by raw minimax, {len(jobs)} states at the start of checks, {sum(n for a,n in ans)} nonterminal visits.')

def main():
    squares,roots=verified_inputs()
    if len(squares)!=52:raise ValueError('incorrect second-move count')
    for y in range(27):
        xs=sorted(x for x,t in squares if t==y)
        if xs:print(f'row {y}: columns {xs}')
    ext='.exe' if sys.platform=='win32' else ''
    with TemporaryDirectory() as tmp:
        folder=Path(tmp);check=folder/('proof'+ext);mini=folder/('mini'+ext)
        subprocess.run(['g++','-O3','-std=c++17',str(HERE.parent/'period8'/'check_period8.cpp'),'-o',str(check)],check=True)
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'clean_audit.cpp'),'-o',str(mini)],check=True)
        total_nodes=total_moves=0
        for name,family in roots.items():
            expanded=folder/'nodes.txt'
            with gzip.open(HERE/'trees'/(name+'.gz'),'rb') as z,expanded.open('wb') as f:shutil.copyfileobj(z,f)
            line=subprocess.run([str(check),str(expanded)],input=' '.join(map(str,family)),text=True,capture_output=True,check=True).stdout.strip()
            words=line.split();total_nodes+=int(words[3]);total_moves+=int(words[6])
        print(f'{len(squares)} second moves, {len(roots)} distinct local games, {total_nodes} proof nodes, {total_moves} branches checked.')
        verify_four(mini)
if __name__=='__main__':main()

