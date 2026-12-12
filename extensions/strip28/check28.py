"""Check height 28. The sibling strip27 directory supplies the base games and the unchanged C++ checkers."""
from collections import Counter
from pathlib import Path
from contextlib import contextmanager
from copy import deepcopy
import argparse,json,subprocess,sys,tempfile
import extend
from extend import BASE,HERE,ORDER,G
import check as old
import four,middle,tiny,bridge

@contextmanager
def data_at(where):
    roots=old.ROOT,G.ROOT
    old.ROOT=G.ROOT=where
    try:yield
    finally:old.ROOT,G.ROOT=roots

def negative_controls():
    rows=json.loads((HERE/'plans14.json').read_text(encoding='utf8'))['end14']
    book=extend.prepare()
    cases={}
    cases['one missing first move']=rows[1:]
    third=next(s for s in rows if len(s['line'])==3)
    cases['one missing third move']=[r for r in rows if r is not third]
    a=deepcopy(rows)
    a[0]['line'][0][1]=a[0]['line'][0][0]
    cases['white on a black cell']=a
    b=deepcopy(rows)
    b[0]['pieces'][1]=b[0]['pieces'][0]
    cases['overlapping subgames']=b
    c=deepcopy(rows)
    f=next(r for r in c if len(r['line'])==2)
    f['line'][0][1]=3
    cases['white sees the future']=c
    d=deepcopy(rows)
    f=next(r for r in d if len(r['line'])==3)
    f['line'].pop()
    cases['cut and continue at the same node']=d
    for label,table in cases.items():
        for audit in (lambda t:extend.proof(deepcopy(book),t),extend.second):
            try:audit(table)
            except ValueError:pass
            else:raise RuntimeError('accepted '+label)
        print('PASS both audits rejected',label,flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hash',action='store_true',help='verify manifest(s) with SHA-256')
    parser.add_argument('--lean',action='store_true',help='build Lean modules from source')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--smoke',action='store_true',help='two short replays and negative tests')
    mode.add_argument('--full',action='store_true',help='all 20 batches, including strip27')
    mode.add_argument('--only',nargs='+',help='one or more batch names without extensions')
    args=parser.parse_args()
    if args.hash:
        for d in (BASE,HERE):
            with data_at(d):old.hashes()
    spec=G.geometry()
    old.review.main()
    old.writebook.main()
    extend.main()
    old.check(four.active()[1]==middle.S,'listed states and minimax differ')
    middle.main()
    tiny.validate()
    bridge.main()
    if args.lean:subprocess.run([sys.executable,'-B',HERE/'lean.py'],check=True,cwd=HERE)
    batches=dict(spec['batches'])
    old.check(set(batches).isdisjoint(ORDER),'duplicate batch')
    batches.update({tag:'trace' for tag in ORDER})
    keys=args.only or (list(batches) if args.full else ['small','assist'] if args.smoke else [])
    old.check(len(keys)==len(set(keys)) and set(keys)<=set(batches),'bad batch list')
    if args.smoke:negative_controls()
    if not keys:
        print('No certificate replay requested. Use --full for the local strategies.',flush=True)
        return
    totals=Counter()
    with tempfile.TemporaryDirectory(prefix='strip28-') as tmp:
        exes={}
        for tag in keys:
            kind=batches[tag]
            if kind not in exes:exes[kind]=old.build(Path(tmp),kind)
            if tag=='small':old.tamper(exes[kind])
            with data_at(HERE if tag in ORDER else BASE):
                totals+=old.run(exes[kind],tag)
    if len(keys)==len(batches):old.check(totals['roots']==663,'wrong root count')
    print('PASS replay',len(keys),'of',len(batches),'batches',dict(totals),flush=True)
if __name__=='__main__':main()

