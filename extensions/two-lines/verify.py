"""Run the independent Python checks and optionally rebuild the Lean proofs."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--hash",action="store_true",help="check the included SHA-256 manifest")
    p.add_argument("--lean",action="store_true",help="call build.py after the finite checks")
    p.add_argument("--lean-path",help="optional path to the pinned Lean executable")
    ns=p.parse_args()
    if not __debug__ or sys.version_info < (3,10):
        raise RuntimeError("Run with Python 3.10+ without -O.")
    def call(prog,*args):
        print("Checking",prog,flush=True)
        subprocess.run([sys.executable,"-B","-X","utf8",prog,*args],cwd=ROOT,check=True)
    call("check.py",*(["--hash"] if ns.hash else []))
    for source in ("eight.py","weights.py","links.py","star.py","fork.py"):
        call(source)
    if ns.lean or ns.lean_path:
        call("build.py",*([ns.lean_path]if ns.lean_path else []))
    print("PASS selected checks",flush=True)

if __name__=="__main__":main()

