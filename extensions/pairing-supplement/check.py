"""Verify the supplement. No generated binaries need to be trusted or saved."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
def run(*cmd,cwd=ROOT):
    print("\n>",*cmd,flush=True)
    subprocess.run(list(map(str,cmd)),check=True,cwd=cwd)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean',action='store_true',help='also run Lean in a temporary directory')
    args=ap.parse_args()
    py=[sys.executable,'-B','-X','utf8']
    cc=[os.environ.get('CXX','g++'),'-std=c++17','-O3']
    with TemporaryDirectory(prefix="seven-") as tmp:
        for d,stem in [('open','check_lower'),('periodic','check_periodic'),('lower','demand'),('lower','signed'),('eight','verify'),('equality','classify')]:
            exe=Path(tmp)/(stem+('.exe' if os.name=='nt' else ''))
            run(*cc,stem+'.cpp','-o',exe,cwd=ROOT/d)
            run(exe,cwd=ROOT/d)
    for d,p in [('open','check_upper.py'),('periodic','check_words.py'),('.','compare.py'),('periodic','replay.py'),('equality','count.py'),('equality','profiles.py'),('equality','entropy.py'),('equality','bridges.py')]:
        run(*py,p,cwd=ROOT/d)
    if args.lean:
        run(*py,'verify.py',cwd=ROOT/'lean')
    print('\nPASS: all requested checks.',flush=True)
if __name__=='__main__':
    main()

