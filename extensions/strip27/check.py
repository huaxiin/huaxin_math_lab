"""Replay the published strategy advice. Python 3.10+ and a C++17 compiler.
No game search is run. The long check is serial to bound memory use.
"""
import argparse
from collections import Counter
import gzip,hashlib,os,re,shutil,subprocess,sys,tempfile,time
from pathlib import Path
import geometry
import review
import writebook

ROOT=Path(__file__).resolve().parent
def check(ok,why):
    if not ok: raise RuntimeError(why)
def hashes():
    n=0
    for line in (ROOT/'SHA256SUMS').read_text('ascii').splitlines():
        digest,rel=line.split('  ',1)
        h=hashlib.sha256()
        with (ROOT/rel).open('rb') as f:
            for block in iter(lambda:f.read(1<<20),b''):h.update(block)
        check(digest==h.hexdigest(),rel+' failed SHA-256')
        n+=1
    check(n>0,'empty manifest')
    print('PASS SHA-256',n,'files',flush=True)
def compiler():
    c=os.environ.get('CXX') or shutil.which('g++') or shutil.which('clang++')
    check(c,'set CXX to the path of a C++17 GCC/Clang compiler')
    return c
def build(tmp,kind):
    name={'trace':'verify','tree':'checkgraph'}[kind]
    path=tmp/(name+('.exe' if os.name=='nt' else ''))
    subprocess.run([compiler(),'-O3','-std=c++17','-DNDEBUG','-march=native',
                    ROOT/(name+'.cpp'),'-o',path],check=True,cwd=ROOT)
    return path
def run(exe,tag):
    start=time.monotonic()
    print('Replaying',tag,flush=True)
    # A file for stdout also avoids platform-dependent pipe-buffer limits.
    with tempfile.TemporaryFile('w+b') as out:
        with gzip.open(ROOT/(tag+'.gz'),'rb') as inp,subprocess.Popen(
             [exe,ROOT/(tag+'.goals')],cwd=ROOT,stdin=subprocess.PIPE,stdout=out) as p:
            try:
                with p.stdin:shutil.copyfileobj(inp,p.stdin,length=1<<18)
            except BrokenPipeError:
                pass
            check(p.wait()==0,tag+' rejected')
        out.seek(0)
        msg=out.read().decode('ascii').splitlines()
    expected=(ROOT/(tag+'.out')).read_text('ascii').splitlines()
    check(msg==expected and msg[-1].startswith('PASS '),tag+' replay differs')
    print(tag,round(time.monotonic()-start,2),'s',msg[-1],flush=True)
    counts=dict((a,int(b)) for a,b in re.findall(r'([a-z]+)=(\d+)',msg[-1]))
    check(len(geometry.load_roots(tag))==counts.get('roots',1),tag+' root count')
    return Counter({k:counts.get(k,1 if k=='roots' else 0)for k in ('roots','nodes','black','forced','references','leaves','bytes')})
def tamper(exe):
    data=gzip.decompress((ROOT/'small.gz').read_bytes())
    for name,other in [('truncated',data[:-1]),('trailing data',data+b'!'),('orphan link',data[:2]+b'\x00'+data[3:]),('abandoned root',data[:3]+b'\xff'+data[4:])]:
        res=subprocess.run([exe,ROOT/'small.goals'],input=other,capture_output=True)
        check(res.returncode!=0 and b'REJECT' in res.stderr,'failed negative control '+name)
    print('PASS rejected truncated, extended, dangling and incomplete proofs',flush=True)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hash',action='store_true',help='check the release manifest')
    parser.add_argument('--lean',action='store_true',help='run the separate Lean modules')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--smoke',action='store_true',help='replay a small sample and four negative controls')
    mode.add_argument('--full',action='store_true',help='replay all strategy certificates (slow)')
    mode.add_argument('--only',nargs='+',help='one or more batch names, without extensions')
    args=parser.parse_args()
    if args.hash:hashes()
    spec=geometry.geometry()
    review.main()
    writebook.main()
    if args.lean:subprocess.run([sys.executable,'-B',ROOT/'lean.py'],check=True,cwd=ROOT)
    batches=spec['batches']
    keys=args.only or (list(batches) if args.full else (['small'] if args.smoke else []))
    check(len(set(keys))==len(keys) and set(keys)<=set(batches),'bad batch list')
    if not keys:
        print('Geometry only. Add --full to replay all local strategies.',flush=True)
        return
    totals=Counter()
    with tempfile.TemporaryDirectory(prefix='strip27-') as tmp:
        exes={}
        for tag in keys:
            kind=batches[tag]
            if kind not in exes:exes[kind]=build(Path(tmp),kind)
            if tag=='small':tamper(exes[kind])
            totals+=run(exes[kind],tag)
    print('PASS replay',len(keys),'of',len(batches),'batches',dict(totals),flush=True)
if __name__=='__main__':main()

