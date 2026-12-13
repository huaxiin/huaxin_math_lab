"""Check the cylinder result with Lean and its matching C driver."""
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
    lean=Path(sys.argv[1] if len(sys.argv)>1 else bundled if bundled.is_file() else shutil.which("lean") or "lean")
    env=os.environ.copy()
    env["ELAN_TOOLCHAIN"]=pin
    prefix=Path(subprocess.check_output([lean,"--print-prefix"],text=True,env=env).strip())
    lean=prefix/"bin"/("lean"+exe)
    leanc=prefix/"bin"/("leanc"+exe)
    version=subprocess.check_output([lean,"--version"],text=True,env=env).strip()
    if "version 4.34.0-rc2," not in version:
        raise RuntimeError("This check uses Lean 4.34.0-rc2")
    print(version,flush=True)
    env["PATH"]=str(prefix/"bin")+os.pathsep+env.get("PATH","")
    t=time.time()
    with tempfile.TemporaryDirectory(prefix="period-seven-") as tmp:
        z=Path(tmp)
        env["LEAN_PATH"]=str(z)
        def run(*args):
            print(args[0].name,args[-1].name,flush=True)
            subprocess.run(args,check=True,cwd=root,env=env)
            print("Elapsed",round(time.time()-t,1),"seconds",flush=True)
        run(lean,"-j1","-R",root,"-o",z/"CylinderModel.olean","-c",z/"model.c",root/"CylinderModel.lean")
        run(lean,"-j1","-R",root,"-o",z/"SweepArithmetic.olean",root/"SweepArithmetic.lean")
        run(lean,"-j1","-R",root,"-o",z/"CylinderEarliest.olean",root/"CylinderEarliest.lean")
        lib=z/("model.dll" if os.name=="nt" else "libmodel.dylib" if sys.platform=="darwin" else "libmodel.so")
        run(leanc,"-O3","-dynamiclib" if sys.platform=="darwin" else "-shared",*([] if os.name=="nt" else ["-fPIC"]),z/"model.c","-o",lib)
        run(lean,"-j1","-R",root,"--load-dynlib="+str(lib),"-o",z/"CylinderProof.olean",root/"CylinderProof.lean")
    print("PASS: Lean cylinder proof",flush=True)
if __name__=="__main__":main()



