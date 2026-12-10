"""Replay each supplied opening tree and the geometry and quantify the covered openings."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import os, subprocess

def ordinary(h):
    targets={frozenset((x,y+x*m) for x in range(4)) for m in (-1,0,1) for y in range(h) if 0<=y+3*m<h}
    targets.update(frozenset((x,y+j) for j in range(7)) for x in range(4) for y in range(h-6))
    return targets

def cap(h):
    segments=[[(x,t) for t in range(4)] for x in range(4)]
    segments.extend([[(2,0),(1,1),(0,2)],[(1,0),(2,1),(3,2)],[(1,0),(0,1)]])
    return ordinary(h)|{frozenset((x,h-1-t) for x,t in g) for g in segments}

def geom(a,b):
    h=a+b
    pieces=cap(a)|{frozenset((x,h-1-y) for x,y in g) for g in cap(b)}
    if not all(any(p<=g for p in pieces) for g in ordinary(h)):raise ValueError("bad seam")

def main():
    root=Path(__file__).resolve().parent
    with TemporaryDirectory() as td:
        wd=Path(td)
        with ZipFile(root/'trees.zip') as ar:ar.extractall(wd)
        exe=wd/('replay.exe' if os.name=='nt' else 'replay')
        subprocess.run(['g++','-O3','-std=c++17',str(root/'replay_chosen.cpp'),'-o',str(exe)],check=True)
        certs=sorted(wd.glob('*/*.cert'))
        results=subprocess.run([str(exe),*map(str,certs)],capture_output=True,text=True,check=True)
        profiles={};nodes=edges=0
        for line in results.stdout.splitlines():
            h,k,q,b,w,n,e=map(int,line.split())
            profiles.setdefault((h,k,q),set()).add(b);nodes+=n;edges+=e
        if len(results.stdout.splitlines())!=len(certs):raise RuntimeError("missing replay")
    print(f'{len(certs)} certificates, {nodes} nonterminal node visits, {edges} checked Black branches')
    always=[key for key,s in profiles.items() if s==set(range(4*key[0]))]
    if set(always)!={(5,5,8),(6,5,10),(7,6,11)}:raise RuntimeError("missing unconditional roots")
    covers = {}
    for H,cutoff,expected in ((12,14,40),(13,15,28)):
        ok=set()
        for (a,k,q),cells in profiles.items():
            for b,K,Q in always:
                if a+b!=H or max(k+Q,q+K)>cutoff:continue
                geom(a,b)
                for cell in cells:
                    y,x=divmod(cell,4)
                    ok.update(4*yy+xx for xx in (x,3-x) for yy in (y,H-1-y))
        if len(ok)!=expected:raise RuntimeError((H,ok))
        print(f'h={H}: deadline {cutoff} holds on {len(ok)} of {4*H} first Black moves. Uncovered:',sorted(set(range(4*H))-ok))
        covers[H] = ok
    return covers

if __name__=='__main__':main()
