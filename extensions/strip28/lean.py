"""Build the structural proof for the 28-row strip and the limit theorems, with no mathlib."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from extend import BASE

def main():
    root=Path(__file__).resolve().parent
    pin="leanprover/lean4:v4.34.0-rc2"
    exe=".exe" if os.name=="nt" else ""
    bundled=Path.home()/".elan"/"toolchains"/pin.replace("/","--").replace(":","---")/"bin"/("lean"+exe)
    theory="--theory" in sys.argv[1:]
    paths=[t for t in sys.argv[1:] if t!="--theory"]
    lean=Path(paths[0] if paths else bundled if bundled.is_file() else shutil.which("lean") or "lean")
    env=os.environ.copy()
    env["ELAN_TOOLCHAIN"]=pin
    prefix=Path(subprocess.check_output([lean,"--print-prefix"],text=True,env=env).strip())
    lean=prefix/"bin"/("lean"+exe)
    version=subprocess.check_output([lean,"--version"],text=True,env=env).strip()
    if "version 4.34.0-rc2," not in version:
        raise RuntimeError("This check uses Lean 4.34.0-rc2")
    print(version,flush=True)
    env["PATH"]=str(prefix/"bin")+os.pathsep+env.get("PATH","")
    t=time.time()
    with tempfile.TemporaryDirectory(prefix="four-wide-") as tmp:
        z=Path(tmp)
        env["LEAN_PATH"]=str(z)
        def run(*args):
            print(args[0].name,args[-1].name,flush=True)
            subprocess.run(args,check=True,cwd=root,env=env)
            print("Elapsed",round(time.time()-t,1),"seconds",flush=True)
        old=("Relay","StripGeometry","First","Cut","Book","Plane","Witness")
        new=("Heights","Seam","Physical","Frontier","Compact","Limit","HalfLine")
        new+=("Faces","Chain","Obstruction","Filter","Mirror","Repeat","Series","Attack","Tight","BridgeFour","Thin","Periodic")
        if theory:
            old=old[:5]
            new=tuple(x for x in new if x!="Frontier")
        for folder,modules in [(BASE,old),(root,new)]:
            for name in modules:
                run(lean,"-j1","-R",folder,"-o",z/(name+".olean"),folder/(name+".lean"))
    if not theory:print("PASS: the 663 local claims imply a defense through height 28.",flush=True)
    print("PASS: compactness, interface classification, iteration and short-block exclusions.",flush=True)
if __name__=="__main__":main()


