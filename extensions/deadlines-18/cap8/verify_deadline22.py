"""Reproduce the cap (9,13) certificate and the unconditional height-16 join."""
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
import argparse
import gzip
import os
import shutil
import subprocess
import tempfile
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
ARCHIVE=HERE.parents[1]/"finite-strips"


def seam_geometry():
    def normal(h):
        transverse={frozenset((x,y+m*x) for x in range(4))
                    for m in (-1,0,1) for y in range(h) if 0<=y+3*m<h}
        return transverse|{frozenset((x,y+i) for i in range(7))
                           for x in range(4) for y in range(h-6)}
    cap=normal(8)|{frozenset((x,7-i) for i in range(4)) for x in range(4)}
    cap|={frozenset(s) for s in [((2,7),(1,6),(0,5)),((1,7),(2,6),(3,5)),((1,7),(0,6))]}
    embedded=cap|{frozenset((x,15-y) for x,y in local) for local in cap}
    full=normal(16)
    assert len(full)==82 and len(cap)==33
    assert min(map(len,cap))==2 and [g for g in cap if len(g)==2]==[frozenset(((1,7),(0,6)))]
    assert all(any(c<=g for c in embedded) for g in full)
    assert all(t>=9 and (22-t)>=9 for t in range(23) if t<=13 and 22-t<=13)
    print("Geometry: 33 goals per cap; all 82 ordinary targets covered; max(9+13,13+9)=22.",flush=True)


def replay(work,compiler,workers):
    seam_geometry()
    suffix=".exe" if os.name=="nt" else ""
    short=work/("short"+suffix)
    subprocess.run([compiler,"-std=c++17","-O3",str(ARCHIVE/"verify_selected.cpp"),"-o",str(short)],check=True)
    nodes=work/"short-nodes.txt"
    with gzip.open(ARCHIVE/"short_nodes.txt.gz","rb") as src,nodes.open("wb") as dst:
        shutil.copyfileobj(src,dst)
    subprocess.run([str(short),"8",str(nodes),"8","13"],cwd=ARCHIVE,check=True)
    roots={b:w for b,w,_ in (map(int,l.split()) for l in (ARCHIVE/"short_roots.txt").read_text().splitlines())}
    assert len(roots)==12 and roots[29]==24
    with ZipFile(HERE/"additional-trees.zip") as archive:
        for name in archive.namelist():
            mode,leaf=name.split("/")
            assert mode in ("strict","standard") and leaf.startswith("b") and leaf.endswith(".cert")
            assert all(z.isdigit() for z in leaf[1:-5].split("_"))
        archive.extractall(work)
    jobs=[]
    for mode in ["standard","strict"]:
        exe=work/(mode+"-replay"+suffix)
        flags=["-DSTRICT_PRIVATE"] if mode=="strict" else []
        subprocess.run([compiler,"-std=c++17","-O3",*flags,str(HERE/"replay.cpp"),"-o",str(exe)],check=True)
        tasks=sorted((work/mode).glob("*.cert"))
        jobs.extend((exe,tasks[i:i+6]) for i in range(0,len(tasks),6))

    def batch(job):
        exe,paths=job
        proc=subprocess.run([str(exe),"9","13",*map(str,paths)],capture_output=True,text=True,check=True)
        rows=[list(map(int,line.split())) for line in proc.stdout.splitlines()]
        assert len(paths)==len(rows)
        for path,(a,w,b,r,n,k) in zip(paths,rows):
            assert path.stem==f"b{a}_{w}_{b}" and w==29
            assert len({a,b,w,r})==4 and {a,b}!={24,29}
        return rows
    with ThreadPoolExecutor(max_workers=workers) as pool:
        rows=[row for batch_rows in pool.map(batch,jobs) for row in batch_rows]
    extra={frozenset((a,b)) for a,w,b,r,n,k in rows}
    required={frozenset(e) for e in combinations([i for i in range(32) if i!=29 and roots.get(i)!=29],2)}
    assert extra==required and len(rows)==len(extra)==210
    total=0
    for first in range(32):
        white=24 if first==29 else 29
        for second in set(range(32))-{white,first}:
            assert roots.get(first)==white or roots.get(second)==white or frozenset((first,second)) in extra
            total+=1
    assert total==960
    print("Additional trees checked: %d; decision nodes counted per tree: %d; Maker branches: %d."%
          (len(rows),sum(r[4] for r in rows),sum(r[5] for r in rows)),flush=True)
    print("Local ordered openings covered: 960/960. Global bound: d(16) <= 22.",flush=True)


if __name__=="__main__":
    if not __debug__:raise ValueError("Run without -O")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler",default="g++")
    parser.add_argument("--workers",type=int,default=4)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:replay(Path(temp),args.compiler,args.workers)
