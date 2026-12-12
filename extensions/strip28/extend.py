"""Verify the end-block table twice and transcribe it for the Lean checker.
Only standard Python is used. No candidate-search code is imported.
"""
from pathlib import Path
from collections import Counter, defaultdict
from functools import reduce
import csv, io, json, sys
HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'strip27'
if not BASE.is_dir():
    BASE=HERE.parent/'twentyseven'
sys.path.insert(0,str(BASE))
import geometry as G
import review as R
import writebook as W
from geometry import need
ORDER=['set1','set2','set3','assist','links5','ten','last14']

def prepare():
    book=W.Book().compile()
    book.out=book.out[:book.cap13+1]
    need(book.cap13==202 and book.out[-1][:69]==[68,*G.cap(13)],'unexpected C13 data')
    need(len(book.keys)==489,'wrong base')
    book.counts.clear()
    prev=G.ROOT
    try:
        G.ROOT=HERE
        for name in ORDER:
            book.roots[name]=G.load_roots(name)
            book.keys.extend((name,i)for i in range(len(book.roots[name])))
    finally:G.ROOT=prev
    need(len(book.keys)==663,'wrong number of components')
    return book

def check_move(rows,seq,n=14):
    m=len(seq)
    used={t for move in seq for t in move}
    if any(len(v['line'])==m for v in rows):
        need(len(rows)==1 and 1<=m<=3,'cut mixed with continuation')
        return None
    groups=defaultdict(list)
    for v in rows:
        b,w=v['line'][m]
        need(type(b)==type(w)==int and 0<=w<4*n and 0<=b<4*n and w!=b,'move range')
        need({b,w}.isdisjoint(used),'repeat')
        groups[b].append(v)
    need(set(groups)==set(range(4*n))-used,('missing legal move at',seq))
    for b,records in groups.items():
        need(len({v['line'][m][1] for v in records})==1,('inconsistent white reply',seq,b))
    return groups

def proof(book,rows):
    audit=G.BoardAudit(book.roots)
    tally=Counter()
    def leaf(v,B,W):
        used=B|W
        hard=[];ends=[]
        mask=(1<<56)-1
        need(v['h']==14 and len(v['pieces'])==2,'wrong end or split')
        for r in v['pieces']:
            local=audit.resolve(14,r,B|W)
            real=reduce(int.__or__,local,0)&mask
            need(not (used&real),'overlapping pieces')
            used|=real
            soft=[]
            for g in local:
                need(0<g<1<<57 and g&mask,'bad auxiliary vertex')
                if g>mask:soft.append(g&mask)
                else:hard.append(g)
            ends.append(soft)
        cross=[a|b for a in ends[0]for b in ends[1]]
        tally['possible joins']+=len(cross)
        for g in G.cap(14):
            if g&W:tally['blocked']+=1
            elif G.include(hard,g&~B):tally['ordinary']+=1
            elif G.include(cross,g&~B):tally['relay']+=1
            else:raise ValueError(('unprotected goal',v['line'],tuple(G.cells(g))))
        return book.lower(v)
    def walk(recs,seq,B,W):
        d=check_move(recs,seq)
        if d is None:return leaf(recs[0],B,W)
        entries={}
        for b,part in sorted(d.items()):
            w=part[0]['line'][len(seq)][1]
            need(not G.include(G.cap(14),B|1<<b),('black wins before a response',seq,b))
            entries[b]=(w,walk(part,seq+[[b,w]],B|1<<b,W|1<<w))
        return book.choose(WB(G.cap(14),B,W),entries)
    WB=W.residual
    end=walk(rows,[],0,0)
    need(end==len(book.out)-1 and book.counts=={0:6,1:319},'rule counts')
    need(all((k,i) in audit.used for k in ORDER for i in range(len(book.roots[k]))),'unused extra game')
    need(tally['blocked']+tally['ordinary']+tally['relay']==319*75,'target count')
    print('PASS mask audit',dict(tally),'and',end+1,'Lean steps including C13',flush=True)
    return book.data()

def second(rows):
    # A separate encoding on sets of coordinate pairs. The only shared input
    # with the mask audit is the published table and the individual goals.
    old=R.HERE
    def fetch(k):
        R.HERE=HERE if k in ORDER else BASE
        return original(k)
    original=R.local
    output=io.StringIO()
    writer=csv.writer(output,lineterminator='\n')
    writer.writerow(['first_black','first_white','second_black','second_white','third_black','third_white'])
    rules={}
    try:
        R.local=fetch
        for v in rows:
            R.ensure(v['h']==14,'height')
            prefix=()
            blacks=set()
            for b,w in v['line']:
                blacks.add(R.xy(b))
                R.ensure(not any(e<=blacks for e in R.end(14)),'black win')
                R.ensure(prefix not in rules or rules[prefix] is not None,'extra move after a cut')
                reply=rules.setdefault(prefix,{})
                R.ensure(reply.setdefault(b,w)==w,'anticipatory response')
                prefix+=((b,w),)
            R.ensure(prefix not in rules,'duplicated leaf')
            rules[prefix]=None
            R.tails(v,True)
            writer.writerow([z for move in prefix for z in move]+['']*(6-2*len(prefix)))
    finally:
        R.local=original
        R.HERE=old
    for seq,d in rules.items():
        if d is None:continue
        R.ensure(set(d)==set(range(56))-{u for m in seq for u in m},'uncovered black response')
    R.ensure(Counter(len(v['line'])for v in rows)=={1:52,2:215,3:52},'unexpected tree')
    a={R.transform(g,lambda x,t:(x,13-t))for g in R.end(14)}
    b={R.transform(g,lambda x,t:(x,14+t))for g in R.end(14)}
    for seven in R.usual(28):
        R.ensure(any(t<=seven for t in a|b),('uncovered seam',seven))
    count=0
    for x0 in range(-4,0):
        for y in range(28):
            for dx,dy in [(1,0),(1,1),(1,-1),(0,1)]:
                if not 0<=y+6*dy<28:continue
                segment=R.line(x0,y,dx,dy,7)
                found=False
                for start in (-4,0,4):
                    taken={(x-start,t) for x,t in segment if start<=x<start+4}
                    if any(e<=taken for e in R.usual(28)):found=True
                R.ensure(found,('uncovered seven',segment))
                count+=1
    R.ensure(count==376 and len(R.usual(28))==166,'physical targets')
    print('PASS coordinate audit, 56 first moves, 319 leaves, 166 targets,',count,'types of sevens',flush=True)
    return output.getvalue()

def main(save=False):
    plan=json.loads((HERE/'plans14.json').read_text(encoding='utf8'))
    need(plan['batches']==ORDER,'wrong order')
    rows=plan['end14']
    book=prepare()
    d=proof(book,rows)
    t=second(rows)
    for name,txt in [('cuts14.dat',d),('responses.csv',t)]:
        if save:(HERE/name).write_bytes(txt.encode('ascii'))
        need((HERE/name).read_text(encoding='ascii')==txt,('derived file differs',name))
    print('PASS C14 book, 174 additional roots, 663 in all',flush=True)
    return book
if __name__=='__main__':main('--save' in sys.argv)

