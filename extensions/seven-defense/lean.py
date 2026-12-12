"""Check the middle tile, the lower tests on one seam, and geometric coverage."""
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
    with tempfile.TemporaryDirectory(prefix="four-wide-") as tmp:
        z=Path(tmp)
        env["LEAN_PATH"]=str(z)
        def run(*args):
            print(args[0].name,args[-1].name,flush=True)
            subprocess.run(args,check=True,cwd=root,env=env)
            print("Elapsed",round(time.time()-t,1),"seconds",flush=True)
        run(lean,"-j1","-R",root,"-o",z/"StripGeometry.olean",root/"StripGeometry.lean")
        for name in ("Seam","Port"):
            if os.environ.get("ONLY_MODEL") not in (None,name): continue
            source=name+"Model"
            proof=name+"Proof"
            run(lean,"-j1","-R",root,"-o",z/(source+".olean"),"-c",z/(source+".c"),root/(source+".lean"))
            lib=z/(source+".dll" if os.name=="nt" else "lib"+source+".dylib" if sys.platform=="darwin" else "lib"+source+".so")
            run(leanc,"-O3","-dynamiclib" if sys.platform=="darwin" else "-shared",*([] if os.name=="nt" else ["-fPIC"]),z/(source+".c"),"-o",lib)
            run(lean,"-j1","-R",root,"--load-dynlib="+str(lib),"-o",z/(proof+".olean"),root/(proof+".lean"))
    print("PASS: selected Lean modules",flush=True)
if __name__=="__main__":main()
