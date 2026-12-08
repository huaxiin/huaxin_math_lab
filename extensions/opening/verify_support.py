"""Verify the 142 alternative defenses on the ordinary 4 x 27 board."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys
from geometry import HERE,ordinary,endblock,canonical

def mincover(vertices,edges):
    verts=sorted(vertices)
    ids={p:i for i,p in enumerate(verts)}
    nb=[0]*len(verts)
    for p,q in edges:
        i,j=ids[p],ids[q]
        nb[i]|=1<<j;nb[j]|=1<<i
    @lru_cache(None)
    def maximum_independent(mask):
        if not mask:return 0
        i=max((v for v in range(len(nb)) if mask>>v&1),key=lambda v:(nb[v]&mask).bit_count())
        if not nb[i]&mask:return mask.bit_count()
        return max(maximum_independent(mask&~(1<<i)),1+maximum_independent(mask&~((1<<i)|nb[i])))
    return len(verts)-maximum_independent((1<<len(verts))-1)

def main():
    slopes={'H':0,'D+':1,'D-':-1}
    all_targets=set(ordinary(27))
    if len(all_targets)!=159:raise ValueError('board goals')
    graph=set();jobs=set();verts=set()
    for edges,(m,a,l,r) in json.loads((HERE/'line_pairs.json').read_text()):
        p,q=map(tuple,edges)
        graph.add(frozenset((p,q)));verts.update((p,q))
        omitted={frozenset((x,c+slopes[tag]*x) for x in range(4)) for tag,c in edges}
        if len(omitted)!=2 or not omitted<=all_targets or not (1<=m<=4 and a<=13 and 27-a-m<=13):raise ValueError('geometry')
        ends=endblock(0,a,True,l)|endblock(a+m,27-a-m,False,r)
        central=set()
        for g in all_targets-omitted:
            if any(f<=g for f in ends):continue
            part=frozenset((x,y-a) for x,y in g if a<=y<a+m)
            if len(part)<2:raise ValueError('uncovered')
            central.add(part)
        jobs.add((m,canonical(m,central)))
    if len(graph)!=142 or len(verts)!=23:raise ValueError('pair list')
    pairs=[tuple(e) for e in graph]
    with TemporaryDirectory() as td:
        exe=Path(td)/('raw.exe' if sys.platform=='win32' else 'raw')
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'clean_audit.cpp'),'-o',str(exe)],check=True)
        rows=[' '.join(map(str,(4*m,0,0,len(gs),*gs))) for m,gs in jobs]
        ans=subprocess.run([str(exe)],input='\n'.join(rows)+'\n',text=True,capture_output=True,check=True).stdout.splitlines()
        if len(ans)!=len(jobs) or any(row.split()[0]!='1' for row in ans):raise ValueError('local game')
    if mincover(verts,pairs)!=16:raise ValueError('global cover')
    for slope in ('D+','D-'):
        es=[(p,q) for p,q in pairs if p[0]==q[0]==slope]
        vs={v for pq in es for v in pq}
        if mincover(vs,es)!=6:raise ValueError('cover for slope')
        print(slope,sorted(v[1] for v in vs),'cover >= 6')
    print(f'{len(graph)} pairs, {len(jobs)} distinct geometry checks, {len(verts)} line vertices, minimum vertex cover 16.')
if __name__=='__main__':main()

