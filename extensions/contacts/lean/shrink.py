"""Optional White packet production after extract.py. No proof uses it as an oracle."""
from pathlib import Path
import json,sys,os,subprocess,tempfile
ROOT=Path(__file__).resolve().parent

def compress(d,selected=()):
    games=json.loads((d/'positions.json').read_text())
    with tempfile.TemporaryDirectory(dir=d) as tmp:
        temp=Path(tmp)
        exe=temp/('compact.exe' if os.name=='nt' else 'compact')
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++17',
                        str(ROOT.parents[1]/'mb-lean'/'compress.cpp'),'-o',str(exe)],check=True)
        groups={}
        for name,(win,base) in games.items():
            if not win:continue
            if selected and not any(name.startswith(s) for s in selected):continue
            target=d/(name+'.dat')
            if tuple(base) in groups:
                if not target.exists():
                    try:os.link(groups[tuple(base)],target)
                    except OSError:
                        import shutil
                        shutil.copyfile(groups[tuple(base)],target)
                continue
            if not target.exists():
                buf=temp/'packet'
                p=subprocess.run([str(exe),str(d/(name+'.raw')),str(buf)],input=' '.join(map(str,[len(base)]+base)),
                                 text=True,stdout=subprocess.PIPE,check=True)
                buf.replace(target)
                print(name,p.stdout.strip(),target.stat().st_size,flush=True)
            groups[tuple(base)]=target
if __name__=='__main__':compress(Path(sys.argv[1]).absolute(),sys.argv[2:])
