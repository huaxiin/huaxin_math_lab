"""Check the included finite data and optionally rebuild all Lean modules."""
import argparse
from pathlib import Path
from hashlib import sha256
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def check_files():
    seen=set()
    for entry in (ROOT/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        digest,name=entry.split('  ',1)
        if name in seen or Path(name).name!=name or digest!=sha256((ROOT/name).read_bytes()).hexdigest():
            raise ValueError(name)
        seen.add(name)
    assert len(seen)>100
    assert {p.name for p in ROOT.glob("*.lean")} <= seen
    print("PASS SHA-256",len(seen),"entries",flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--hash",action="store_true",help="check the included SHA-256 manifest")
    p.add_argument("--lean",action="store_true",help="call build.py after the finite checks")
    p.add_argument("--lean-path",help="path to the pinned Lean executable")
    ns=p.parse_args()
    if not __debug__ or sys.version_info < (3,10):
        raise RuntimeError("Run with Python 3.10+ without -O.")
    def call(prog,*args):
        print("Checking",prog,flush=True)
        subprocess.run([sys.executable,"-B","-X","utf8",prog,*args],cwd=ROOT,check=True)
    if ns.hash: check_files()
    for source in ("arrows.py","directions.py","check.py","probes.py","eight.py","mix.py","colours.py"):
        call(source)
    if ns.lean or ns.lean_path:call("build.py",*([ns.lean_path]if ns.lean_path else []))
    print("PASS selected checks",flush=True)

if __name__=="__main__":main()


