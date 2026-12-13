"""Compute d! times the leading coefficient in n for h=7*n+r.
The endpoints are enumerated independently of the Boolean refutations.
The degree table and the eight certified endpoint fees are inputs.
Python 3.10+ and a C++17 compiler; no solver or Python package required.
"""
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile
from geometry import BASE, require, minimum, TYPES
from growth import FEE, WORDS, DEGREE, flip, rotate, line, distance

EXPECTED = {
    '00':(18,18,256,2460,14436,42408,354),
    '10':(12605472,648,1080,2376,2790720,648,1080),
    '11':(3165696,1256320,893952,772800,1025920,1563520,483840),
    '12':(222080,2315840,1125120,1502208,50688,580608,981504)
}

Q = [''.join(map(str,w)) for w in product(range(4),repeat=7)
     if min(w)==0 and max(w)==3 and all(abs(w[i]-w[i-1])<=1 for i in range(7))]
require(len(Q)==42,'phase alphabet')


def orient(p,r,rev):
    return ''.join(map(str,rotate(p,r,rev)))


def matrix(p,q):
    # If the phase changes, at least one double-black pair must be
    # paid for each changed unit. Only one unit is available here.
    d=sum(abs(int(x)-int(y))for x,y in zip(p,q))
    if d:
        return int(d==1)
    # Of 21 originally white flank sites, exclude a sole white in its
    # column. Only an innermost flank column can have a lone white.
    return 21-int(p.count('0')==1)-int(p.count('3')==1)


def geometric_transition(p,q):
    # Cross-check without the formula. Use a single row with four
    # black flank cells. The two unaffected seven-row pieces on its sides
    # determine every crossing local test.
    ans=0
    flanks=(0,1,2,7,8,9)
    for r in range(7):
        start=[line(int(p[(r+i)%7]))for i in range(-7,0)]
        end=[line(int(q[(r+i)%7]))for i in range(1,8)]
        # The repeated exclusive pairs on either side can only be
        # continued by a row containing the union of their black cells.
        req={x for x in flanks if start[0][x]=='X' or end[-1][x]=='X'}
        if len(req)>4:
            continue
        choices=[req] if len(req)==4 else [req|{x} for x in flanks if x not in req]
        for s in choices:
            row=''.join('X' if x in s else 'O' if x in flanks else '.' for x in range(10))
            w=start+[row]+end
            if any(len({a[x] for a in w[i:i+7]})<2 for i in range(1,8) for x in flanks):
                continue
            # A failed support uses one of the clauses in (3). Tests
            # entirely in the untouched words hold by the phase theorem.
            ok=True
            for i in (1,2,3):
                for j in range(1,5-i):
                    x,y=3-i,6+j
                    d=y-x
                    for u in range(7-d,8):
                        if ((w[u][x]=='O' and w[u+d][y]=='O') or
                            (w[u][y]=='O' and w[u+d][x]=='O')):
                            ok=False
                            break
                    if not ok:
                        break
                if not ok:
                    break
            if ok:
                ans+=1
    return ans


def pairs(c,r):
    # The first and last exteriors are the portions outside the long
    # runs. In a leading template their charges leave exactly d units.
    d=DEGREE[c][r]
    s=minimum(c,35+r)
    for t in range(3*int(flip(c[0])),s-3*int(flip(c[1]))+1):
        p,q=flip(c[0]),flip(c[1])
        for a in range(FEE[p][t],5*s-d-FEE[q][s-t]+1):
            b=5*s-d-a
            if d:
                # A template of top degree has d gaps. Exclude strictly
                # larger total gap cost by the phase-distance inequality.
                for b0 in range(FEE[q][s-t],b):
                    x,y=WORDS.get((p,t,a)),WORDS.get((q,s-t,b0))
                    require(x and y and distance(x,y,r,c[1]=='2')>5*s-a-b0,
                            ('unruled extra interior charge',c,r,t,a,b0))
            yield (p,t,a),(q,s-t,b)


def tasks():
    required=set()
    for c in TYPES:
        for r,d in enumerate(DEGREE[c]):
            for a,b in pairs(c,r):
                for here,there in ((a,b),(b,a)):
                    u,t,n=here
                    phases=Q
                    if n>FEE[u][t] and there in WORDS and d==0:
                        # With one long run, the endpoints must agree.
                        phases=[orient(p,r,c[1]=='2') for p in WORDS[there]]
                    required.update([(*here,q) for q in phases])
    return sorted(required)


def collect():
    needed=tasks()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/('ends.exe' if os.name=='nt' else 'ends')
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                        BASE/'ends.cpp','-o',exe],check=True)
        lines=''.join(' '.join(map(str,z))+'\n' for z in needed)
        src=subprocess.check_output([exe],input=lines,text=True)
    raw=src.splitlines()
    require(len(needed)==len(raw),'unanswered request')
    ans={}
    for key,reply in zip(needed,raw):
        u,t,b,p,n=reply.split()
        require(key==(u,int(t),int(b),p) and p in Q,'endpoint index')
        ans.setdefault(key[:-1],{})[p]=int(n)
    print('PASS',len(raw),'endpoint counts,',sum(sum(v.values())for v in ans.values()),
          'admissible exterior patterns',flush=True)
    return ans


def verify(data):
    M={p:{q:matrix(p,q) for q in Q if matrix(p,q)} for p in Q}
    for p in Q:
        require(len(M[p])==3,'two neighbors and a loop')
        for q in Q:
            require(M[p].get(q,0)==geometric_transition(p,q),('transition',p,q))
    print('PASS 1764 one-row transition counts',flush=True)
    for c in TYPES:
        values=[]
        for r,d in enumerate(DEGREE[c]):
            total=0
            for x,y in pairs(c,r):
                u={p:data[x].get(p,0) for p in Q}
                for step in range(d):
                    u={p:sum(u[q]*n for q,n in M[p].items())for p in Q}
                total+=sum(u[p]*data[y].get(orient(p,r,c[1]=='2'),0)for p in Q)
            values.append(total)
        print('Difference',c,*values,flush=True)
        require(tuple(values)==EXPECTED[c],'wrong leading term')


if __name__=='__main__':
    verify(collect())

