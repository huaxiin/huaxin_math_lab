"""Rebuild the one-row theorem and the converse in an empty directory without mathlib."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


def main():
    root=Path(__file__).resolve().parent
    pin="leanprover/lean4:v4.34.0-rc2"
    exe=".exe" if os.name=="nt" else ""
    bundled=Path.home()/".elan"/"toolchains"/pin.replace("/","--").replace(":","---")/"bin"/("lean"+exe)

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
        modules=("Relay","StripGeometry","First","Cut","Book","Heights","Attack",
                 "Reflections","Jagged","Steps","Center","Characterization","Example",
                 "Compact","Optimal","Rigid")
        modules+=tuple(f"X{i:02d}"for i in range(13))+("FourCheck","Sharp")
        for name in modules:
            run(lean,"-j1","-M3072","-s16384"if name.startswith("X")or name=="FourCheck"else"-s65536","-DwarningAsError=true","-R",root,
                "-o",z/(name+".olean"),root/(name+".lean"))
    print("PASS one-row gluing, rigidity, exact height criterion, four-row counterexample and example implication.",flush=True)
if __name__=="__main__":main()

