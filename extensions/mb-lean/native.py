"""Build a private Lean checker library. No search code is linked into Lean."""
from pathlib import Path
import json,os,subprocess,shutil,re,sys,time
ROOT=Path(__file__).resolve().parent
PIN=(ROOT/'lean-toolchain').read_text().strip()
def setup(d):
    d.mkdir(exist_ok=True,parents=True)
    env=os.environ.copy()
    env.update(ELAN_TOOLCHAIN=PIN,LEAN_PATH=str(d))
    env.pop("LEAN_SYSROOT",None)
    suf='.exe' if os.name=='nt' else ''
    direct=Path(env.get("ELAN_HOME",Path.home()/'.elan'))/'toolchains'/PIN.replace('/', '--').replace(':','---')/'bin'/('lean'+suf)
    if 'LEAN' in env: direct=Path(shutil.which(env['LEAN']) or env['LEAN'])
    if not direct.is_file():
        lean=shutil.which("lean")
        if not lean:raise RuntimeError('Install '+PIN+' with elan or set LEAN')
        direct=Path(lean)
    p=Path(subprocess.check_output([str(direct),'--print-prefix'],cwd=ROOT,env=env,text=True).strip())
    env['PATH']=str(p/'bin')+os.pathsep+env['PATH']
    ver=subprocess.check_output([str(p/'bin'/('lean'+suf)),'--short-version'],env=env,text=True).strip()
    if ver!=PIN.split(':v')[1]:raise RuntimeError((ver,PIN))
    return env

def call(args,env,d,label):
    t=time.monotonic()
    p=subprocess.run(list(map(str,args)),env=env,cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8',errors='replace')
    s=p.stdout.replace(str(d),'.').replace(str(ROOT),'lean')
    if s.strip():print(s.rstrip(),flush=True)
    if p.returncode or re.search(r"\bsorryAx\b|declaration uses .?sorry|^.*error:",s,re.M):
        raise RuntimeError(f"{label} failed ({p.returncode})")
    print(f'PASS {label} ({time.monotonic()-t:.1f}s)',flush=True)
    return s

def library(d):
    return d/('replay'+('.dll' if os.name=='nt' else '.dylib' if sys.platform=='darwin' else '.so'))
def public_imports(d, name, modules):
    """Tell Lean to import only the exported parts of large proof modules.

    Plain 'lean' without a Lake setup opportunistically maps every private
    part too. In this project each of those contains the entire witness.
    The module header still determines the imports. We only supply paths
    to the public .olean and IR signature written by Lean itself.
    """
    artifacts = {}
    for m in modules:
        public, sig = d/(m+'.olean'), d/(m+'.ir.sig')
        if not public.is_file() or not sig.is_file():
            raise FileNotFoundError(m)
        artifacts[m] = [[str(public)], [str(sig)]]
    header = d/(name+'.setup.json')
    info = dict(name=name, isModule=True, importArts=artifacts,
                dynlibs=[], plugins=[], options={})
    header.write_text(json.dumps(info), encoding='utf8')
    return header

def compile_module(d,env,n,cc=False,dyn=False,folder=ROOT,public=()):
    args=['lean','-j1','-R',folder,'-o',d/(n+'.olean')]
    if public:args+=['--setup='+str(public_imports(d,n,public))]
    if cc:args+=['-c',d/(n+'.c')]
    if dyn:args+=['--load-dynlib='+str(library(d))]
    return call([*args,folder/(n+'.lean')],env,d,n)
def build(d,env,more=(),local=ROOT):
    common=['Game','Packet','Guard','Patch','White']
    base=common+list(more)
    for n in base:compile_module(d,env,n,cc=True,folder=ROOT if n in common else local)
    args=['leanc','-O3','-dynamiclib' if sys.platform=='darwin' else '-shared']
    if os.name!='nt':args+=['-fPIC']
    call([*args,*(d/(n+'.c') for n in base),'-o',library(d)],env,d,'shared Lean checker')
if __name__=='__main__':
    output=Path(sys.argv[1]).resolve()
    build(output,setup(output))
