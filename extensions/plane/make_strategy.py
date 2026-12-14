"""Optional: extract one response to every required black move at every
reachable decision. This producer is independent of the short proof checker.
Never use -O, -DNDEBUG. Peak temporary disk space depends on the search.
"""
from braid import Path,ROOT,goals,response,check,subprocess,os,sys,tempfile,time
def instrumentation():
    text=(ROOT/'flex.cpp').read_text(encoding='utf-8')
    def inject(old,new,n=1):
        nonlocal text
        check(text.count(old)==n,('unrecognized flex.cpp',old))
        text=text.replace(old,new)
    inject('using namespace std;', '#include "strategy_out.hpp"\nusing namespace std;')
    inject('U active,avail,sup,stamp;', 'U active,avail,sup,stamp; uint32_t proof;')
    inject('sup=r.sup;return sup?', 'sup=r.sup;cert.tag=r.proof;return sup?')
    inject('={a,f,sup,ttbl.stamp};','={a,f,sup,ttbl.stamp,cert.tag};')
    inject('++branch;', '++branch;cert.tag=0;')
    inject('U pending=chosen;assert(chosen);','''U pending=chosen;assert(chosen&&chosen==many);
        unsigned char play[64];std::fill(play,play+64,255);
        uint32_t child[64]={};''')
    inject('pending&=~flexible(A,f^bit(j));','''{
                    U done=pending&flexible(A,f^bit(j));
                    for(U t=done;t;t&=t-1)play[id(t)]=j;
                    pending&=~done;
                }''')
    inject('if(r==WHITE){white=true;break;}', 'if(r==WHITE){play[ib]=z;child[ib]=cert.tag;white=true;break;}')
    inject('save(a,f,0);return WHITE;', 'cert.accept(a,f,chosen,play,child);save(a,f,0);return WHITE;',2)
    inject('Lookup T(L);','assert(argc==6);cert.begin(argv[4]);Lookup T(L);')
    inject('Engine s(T,opts,style);s.init(g);', 'Engine s(T,opts,style);s.init(g);assert(!s.touchable);')
    inject('cout<<r<<" "<<s.visits-u', 'assert(r==WHITE);cert.root(ib,iw);cout<<r<<" "<<s.visits-u')
    inject('        return 0;\n    }\n    while(cin>>n>>budget)', '        cert.finish(argv[5]);return 0;\n    }\n    while(cin>>n>>budget)')
    return text
def generate(file,seq=None,log='braid-build.log',goals0=None,level=20,limit=95000000):
    G=goals()if goals0 is None else goals0
    if seq is None:seq=[(i,response(i))for i in range(36)]
    with tempfile.TemporaryDirectory()as wd,open(log,'w',encoding='utf-8')as f:
        wd=Path(wd);source=wd/'extract.cpp';tmp=wd/'raw'
        source.write_text(instrumentation(),encoding='utf-8')
        exe=wd/('extract.exe'if os.name=='nt'else 'extract')
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native','-I',str(ROOT),str(source),'-o',str(exe)],check=True)
        p=subprocess.Popen([str(exe),str(level),'1539','4',str(tmp),str(file)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=f)
        print(len(G),*G,file=p.stdin,flush=True);t=time.time()
        try:
            for b,w in seq:
                print(b,w,limit,file=p.stdin,flush=True)
                r=p.stdout.readline().strip()
                check(r and r.split()[0]=='1',('no reply',b,w))
                print(b,w,r,tmp.stat().st_size,round(time.time()-t,2),file=f,flush=True)
        finally:
            p.stdin.close();check(p.wait()==0,'generation failed')
        print('DONE',len(seq),Path(file).stat().st_size,round(time.time()-t,2),file=f)
if __name__=='__main__':generate(*sys.argv[1:])
