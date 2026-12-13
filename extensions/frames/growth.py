"""Verify optimal frame growth for each residue class, by two-sided bounds.

A clean run has >=14 inner rows with exactly 3 black flank cells each.
Positions count as different if a color, or the location of the hole, differs.
Only the head constraints below require a finite Boolean refutation.
"""
import itertools
import json
from geometry import BASE, TYPES, minimum, validate, make, require
from formula import constraints


# Lines indexed by the number of top or bottom padding rows.
FEE = {'0':{0:4,1:4,2:5,3:6},'1':{3:20,4:22,5:23,6:24}}
WORDS = {
    ('0',0,4):('0123210','0123211','0123221','3210112','3210122','3210123'),
    ('0',1,4):('0123211','0123221','3210112','3210122'),
    ('0',2,5):('0123211','0123221','3210112','3210122'),
    ('0',1,5):('0123210','0123211','0123221','0123321','1123210','1223210',
               '1232110','1232210','1233210','2100123','2101123','2101223',
               '2110123','2210123','3210012','3210112','3210122','3210123'),
    ('1',3,20):('0012321','0112321','0122321','1012232','1012321','1012322',
                '1012332','1232100','1232101','1232110','1232210','2232101',
                '2322101','2332101'),
    ('1',6,24):('0012321','0112321','0122321')
}
DEGREE = {
    '00':(2,2,0,1,2,6,0),
    '10':(4,0,0,0,4,0,0),
    '11':(1,0,1,0,0,0,1),
    '12':(0,0,0,1,1,1,1)
}


def prefix_cases():
    for d,costs in FEE.items():
        for t,b in costs.items():
            yield d+'0',9,t,b-1
    for d,t,b in WORDS:
        yield d+'0',36 if (d,t,b)==('0',1,5) else 22,t,b


def line(n):
    return 'O'*(3-n)+'X'*n+'....'+'X'*(3-n)+'O'*n


def prefix_cnf(c,h,t,b):
    # The ninth core row is real but incurs no charge for the
    # eight-row fee bounds. It retains the diagonal starting at depth 2.
    f,m=constraints(c,h,t,0,prefix_budget=b,paid_rows=8 if h==9 else h)
    if h==9:
        return f
    # Require the last 14 rows to be clean. Then forbid each of the
    # proposed allowed phases. Unsatisfiability proves containment.
    for y in range(h-14,h):
        for x in range(3):
            f.put(-m[x,t+y],-m[x+7,t+y])
    # The transport lemma proves that the two clean blocks coincide.
    # This remains a necessary condition even though some last diagonals
    # of the prefix have no constraint in the relaxed Boolean formula.
    for y in range(h-14,h-7):
        for x in (0,1,2,7,8,9):
            v,w=m[x,t+y],m[x,t+y+7]
            f.put(v,-w)
            f.put(-v,w)
    for word in WORDS[c[0],t,b]:
        require(len(word)==7 and set(word)<=set('0123'),'phase word')
        f.put(*(m[x,t+y]*(-1 if s=='X' else 1)
                for y in range(h-14,h)
                for x,s in enumerate(line(int(word[y%7]))) if s!='.'))
    return f


def flip(d):
    return '0' if d=='0' else '1'


def rotate(word, residue, reflected):
    return tuple(3-int(word[(residue-1-i)%7]) if reflected else
                 int(word[(residue-1-i)%7]) for i in range(7))


def distance(a,b,residue,ref):
    return min(sum(abs(int(x)-y) for x,y in zip(p,rotate(q,residue,ref)))
               for p in a for q in b)


def max_degree(c,residue):
    """A degree above zero requires two long clean runs. Charge their
    two outer portions, then bound the number of intervening breaks.
    """
    s=minimum(c,35+residue)
    hi=0
    L,R=map(flip,c)
    for t in range(3*int(L),s-3*int(R)+1):
        left=FEE[L][t]
        right=FEE[R][s-t]
        for a in range(left,5*s-right):
            for b in range(right,5*s-a):
                d=5*s-a-b
                # If the budget is tight outside, the first and the last
                # long runs have one of the certified phases. If there is
                # one spare unit outside, a single intervening dirty row
                # places the first long run at start <=22.
                p=WORDS.get((L,t,a))
                q=WORDS.get((R,s-t,b))
                if p and q and distance(p,q,residue,c[1]=='2')>d:
                    continue
                hi=max(hi,d)
    return hi


def compress(rows,top,h):
    out=list(rows[:top+8])
    stretches=[]
    inner=rows[top+8:top+h-8]
    for clean,group in itertools.groupby(inner,lambda r:r.count('X')==3):
        block=list(group)
        if clean and len(block)>=14:
            require(block[7:]==block[:-7],'non-periodic clean run')
            stretches.append(len(out))
            block=block[:14+(len(block)-14)%7]
        out+=block
    out+=rows[top+h-8:]
    return out,stretches


def extend(base,stretches,counts):
    rows=base[:]
    for i,n in reversed(list(zip(stretches,counts))):
        rows[i:i]=base[i:i+7]*n
    return rows


def validate_growth():
    records=json.loads((BASE/'growth.json').read_text(encoding='ascii'))
    catalog={(c,h%7):(h,t,rows) for c,h,t,rows in records}
    require(len(records)==len(catalog)==14,'witness count')
    require(set(catalog)=={(c,r) for c in TYPES for r in range(7) if DEGREE[c][r]},
            'witness keys')
    for c in TYPES:
        for r,d in enumerate(DEGREE[c]):
            require(max_degree(c,r)==d,('wrong upper bound',c,r,d))
            if d:
                h,t,rows=catalog[c,r]
            else:
                h=70+r
                t,rows=make(c,h)
            validate(c,h,t,rows)
            require(h>=30,'witness too short')
            base,q=compress(rows,t,h)
            size=len(rows)-h
            require(len(q)==d+1,('wrong number of long runs',c,h,len(q)))
            validate(c,len(base)-size,t,base)
            seen=set()
            for i in range(d+1):
                for j in range(i,d+1):
                    ns=[0]*(d+1)
                    ns[i]+=1
                    ns[j]+=1
                    v=extend(base,q,ns)
                    validate(c,len(v)-size,t,v)
                    require(compress(v,t,len(v)-size)==(base,q),'wrong reduction')
                    seen.add(tuple(v))
            require(len(seen)==(d+1)*(d+2)//2,'duplicated extension')
        print('Degree',c,DEGREE[c],flush=True)
    print('PASS 28 growth witnesses and numerical implications of the prefix lemmas')
    print('The 14 prefix refutations are required for the upper bounds.')


if __name__=='__main__':
    validate_growth()

