"""Reproducible checks for Horizontal Intervals."""
import argparse
from pathlib import Path
import hashlib,subprocess,sys,time
ROOT=Path(__file__).resolve().parent
PROGRAMS=('make_port.py --check','switch.py --check','review.py','direct.py','stress.py','inner.py','algebra.py')

def hashes():
    found=set()
    for s in (ROOT/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        code,name=s.split('  ',1)
        if Path(name).name!=name or name in found:
            raise ValueError('Invalid manifest')
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=code:
            raise ValueError('Bad file: '+name)
        found.add(name)
    assert set(item.split()[0] for item in PROGRAMS)|{'check.py','lean.py'}<=found
    print('PASS SHA-256',len(found),'entries',flush=True)

def main():
    if not __debug__ or sys.version_info<(3,10):
        raise RuntimeError('Use Python 3.10+ with assertions enabled.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--hash',action='store_true',help='check file digests first')
    p.add_argument('--lean',action='store_true',help='include the Lean checks')
    a=p.parse_args()
    t=time.monotonic()
    if a.hash:hashes()
    for item in PROGRAMS+(('lean.py',) if a.lean else ()):
        args=item.split()
        print('>',item,flush=True)
        subprocess.run([sys.executable,'-B','-X','utf8',*args],cwd=ROOT,check=True)
    print('PASS all requested checks. Lean',a.lean,'in',round(time.monotonic()-t,1),'seconds',flush=True)
if __name__=='__main__':main()

