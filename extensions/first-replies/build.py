"""Rebuild the structural, strip, plane and quantitative results in an empty directory without mathlib."""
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

    paths=sys.argv[1:]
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
    with tempfile.TemporaryDirectory(prefix="direct-seven-") as tmp:
        z=Path(tmp)
        env["LEAN_PATH"]=str(z)
        def run(*args):
            print(args[0].name,args[-1].name,flush=True)
            subprocess.run(args,check=True,cwd=root,env=env)
            print("Elapsed",round(time.time()-t,1),"seconds",flush=True)
        modules=("Relay","StripGeometry","Patterns","Criterion","Seven","Critical","Collision","Counting","Grid","FourPairs","Locality","Crossing","Project","Cut","Paving","Intervals","Pairs","Equivalence","InfinitePairs","Rules","Six","Gadget","Period","Layout","Coverage","SharpSeven","Fan","LayoutEight","SharpEight","Lattice","Mosaic","PlaneEight","OctetRows","OctetSharp","PortLift","Switch","Switches","Prepare","Substitution","Group","Star","StarPlay","Forced","StarTrap","MinimalStar","OneBlack","Pressure","ArrowGrid","ArrowEnds","ArrowOrder","ArrowGame","ArrowFork","ArrowSeven","SixGrid","LiveSix","FiveMoves","Stretch","Program","Corridor","FirstTable","Commitments","Ray","Axial","Isolated","Perp","Tight","Contact","Parallel","Restricted","Gaps","Traces","GapPrice","Telescope","Label","Corners","Combine","BoxSum","Flex","AnyTable","Ninth","Bifurcate","LockFork","Oblique","NoTight","Slack","Four35","Race","Running","SevenRace","PinEnd","East","WindowTransfer","RepeatFive","Player","Straight","CountSix","Observed","ClearBox","Seats","SmallFrame","Lead","SixCharge","FirstCapacity","Widen","Sixth","Paint","Series","Axes72","Wings72","Cross72","Ends72","Averages","Bundle","Global72","ManyDirections","Forecast","OnePlay","Colours","ColourCost")
        for name in modules:
            source=root/(name+".lean")
            body=source.read_text(encoding="utf8")
            for term in ("sorry", "native_decide","admit ","unsafe ","#eval","implemented_by","axiom "):
                if term in body:
                    raise ValueError((name,term))
            run(lean,"-j1","-M1024","-s65536","-DwarningAsError=true","-R",root,
                "-o",z/(name+".olean"),source)
    print("PASS",len(modules),"modules, including countableEquivalence, sharpSeven, sharpEight, sharpPlaneEight, expansionIff, Star.play, Star.trap, Star.critical, unaryIff, doubled, forceSix, forceFive, segmentIff, Arrow.fill, twoSeventeenths, lineNinth, segmentNinth, fourThirtyFifths, withIncoming, planeFive, stripFive, stripSix, freshFive, many, Test.twoHits, changed, Test.plane, emptyRectangle, fourteen, lead, total, genuine, sixth, half, planeSixth, transversalBound, manyDirections, Forecast.execute, Forecast.repeated, Forecast.inOnePlay, Colours.swap, Colours.crossLength and Colours.allGroups.",flush=True)
if __name__=="__main__":main()



