"""Run a selected part of the finite-game checks in this distribution."""
from pathlib import Path
import hashlib,subprocess,sys
ROOT=Path(__file__).resolve().parent
def run(*a):
    print('***',*a,flush=True)
    subprocess.run([sys.executable,'-B',*a],cwd=ROOT,check=True)
def hashes():
    lines=(ROOT/'SHA256SUMS').read_text(encoding='utf8').splitlines()
    if not lines:raise ValueError('empty manifest')
    for row in lines:
        want,name=row.split('  ',1)
        p=(ROOT/name).resolve()
        if not p.is_relative_to(ROOT) or hashlib.sha256(p.read_bytes()).hexdigest()!=want:
            raise ValueError(name)
    print('PASS hashes',len(lines),flush=True)
def main(mode):
    if mode not in ('quick','flex','prove','hash'):
        raise SystemExit('select quick, flex, prove or hash')
    if mode=='hash':
        hashes()
        return
    for item in ('band24.py','shared.py','exchange.py'):run(item)
    engine='geometry' if mode=='quick' else mode
    run('attractor_check.py',engine)
    run('adaptive.py',engine)
    run('coupled.py',engine)
    run('vertical_check.py',engine)
    run('audit2d.py',engine,'all')
    print('PASS bundle',mode,flush=True)
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else 'quick')
