"""Optional C++ witness generation. This code is outside Lean's trusted base.
Use a specified scratch directory. The producer uses one CPU and processes
the finite positions sequentially. Only the extracted decisions reach Lean.
"""
import os, sys, subprocess, tempfile, json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
import adaptive as A, coupled as C, vertical_check as V, attractor_check as Q
def instrument():
    text=(ROOT.parent/'flex.cpp').read_text(encoding='utf-8').split('int main(')[0]
    def inject(old,new,n=1):
        nonlocal text
        if text.count(old)!=n:raise ValueError('unexpected producer input '+old)
        text=text.replace(old,new)
    inject('using namespace std;', '#include "trace.hpp"\nusing namespace std;')
    inject('U active,avail,sup,stamp;', 'U active,avail,sup,stamp; uint32_t proof;')
    inject('sup=r.sup;return sup?', 'sup=r.sup;trace.top=r.proof;return sup?')
    inject('={a,f,sup,ttbl.stamp};','={a,f,sup,ttbl.stamp,trace.top};')
    inject('U&added,U&sup){','U&added,U&sup,Ancestors& chain){')
    inject('sup=added|e;++terminal;', 'trace.black(A,F,e,e,0,nullptr);sup=added|e;++terminal;')
    inject('sup=added|e|t;++terminal;', 'trace.black(A,F,e|t,e&t,0,nullptr);sup=added|e|t;++terminal;')
    inject('U gone=0,rem=0;', 'U gone=0,rem=0,pre=A;')
    inject('gone|=bit(i);added|=e;rem|=e;', '''
                        chain.push(pre,F&~rem,e&~pri);
                        pre^=bit(i);gone|=bit(i);added|=e;rem|=e;''')
    inject('++branch;', '++branch;trace.top=0;Ancestors chain;')
    inject('kernel(a,f,many,pairs,added,sup);','kernel(a,f,many,pairs,added,sup,chain);')
    inject('if(h>=0)return h;', 'if(h>=0){if(h==BLACK)trace.wrap(chain,sup);return h;}')
    inject('++tt;sup=cs|added;return res;', '++tt;sup=cs|added;if(res==BLACK)trace.wrap(chain,sup);return res;')
    inject('U pending=chosen;assert(chosen);','''U pending=chosen;assert(chosen);
        unsigned char play[64];std::fill(play,play+64,255);
        uint32_t child[64]={};''')
    inject('pending&=~flexible(A,f^bit(j));','''{
                    U done=pending&flexible(A,f^bit(j));
                    for(U t=done;t;t&=t-1)play[id(t)]=j;
                    pending&=~done;
                }''')
    inject('if(r==WHITE){white=true;break;}', 'if(r==WHITE){play[ib]=z;child[ib]=trace.top;white=true;break;}')
    inject('save(a,f,0);return WHITE;', 'trace.white(a,f,chosen,play,child);save(a,f,0);return WHITE;',2)
    inject('U merged=b|mate,remain=wset;', 'U merged=b|mate,remain=wset,slots=0;uint32_t kids[64];')
    inject('merged|=S;', 'slots|=w;kids[z]=trace.top;merged|=S;')
    inject('sup=added|merged;save(a,f,merged);','''trace.black(a,f,merged,b,slots,kids);
                    sup=added|merged;save(a,f,merged);trace.wrap(chain,sup);''')
    return text+'''
int main(int argc,char**argv){
    assert(argc==4);int who=atoi(argv[1]);
    int n;assert(cin>>n&&n>0&&n<=64);
    vector<U>g(n);for(auto&e:g)assert(cin>>e);
    Lookup T(18);Engine s(T,515,4);s.init(g);
    trace.begin(argv[2],argv[3],who);trace.edges=s.edge;
    U sup=0;int res=s.solve(s.initial,s.universe,120000000,sup);
    cout<<res<<" "<<s.visits<<" "<<s.branch<<" ";
    assert(res==who);trace.finish();
}
'''
def bits(s):return tuple(map(int,s))
def caps(f):
    return [bits(s) for s in (ROOT.parent/f).read_text().splitlines() if s]
def goals():
    # Each generated instance is checked against a separate Lean geometry.
    g={}
    def save(k,win,m):
        assert k not in g
        g[k]=(int(win),list(A.family(m)))
    fixed=[1,4,8,1,1,8,1,13,13,4,13,1,13,8,1,13,17,20,29,17,17,24,20,29,29,20,29,17,29,24,20,29]
    for b,w in enumerate(fixed):save('win%02d'%b,1,A.cleared(V.goalset(V.WIN,False),[b],[w]))
    for i,p in enumerate(caps('cap8.txt')):
        if max(p)>4:continue
        for r,row in enumerate([p,p[4:]+p[:4]]):
            save('pre%02d%d'%(i,r),0,V.goalset(row,False))
    for i,p in enumerate(caps('dyncap-soft.txt')):
        save('cap%02d'%i,0,A.cleared(A.board(p,A.SOFT),[4],[1]))
    for i,p in enumerate(caps('pairblind.txt')):
        save('blind%02d'%i,0,A.cleared(C.tagged(p,one=False),[4],[1]))
    for b in range(32):
        k=28 if b>=16 else 0
        for tag,menu in [('joint',A.TABLE),('extra',C.MENU)]:
            w,t=menu[b^k]; w^=k
            p=bits(t)
            if k:p=p[4:]+p[:4]
            h=A.board(p,A.PAIR)
            from itertools import combinations
            L=[v for v in A.V7 if not any(e&v==e for e in h)]
            h=C.tagged(p) if tag=='extra' else A.family(h+tuple(e|f for e,f in combinations(L,2)))
            save(tag+'%02d'%b,1,A.cleared(h,[b],[w]))
        if b in Q.BAD:
            q={4:1,8:13,20:17,24:29}[b]
            for i,v in enumerate(Q.LOSS):save('no%02d%d'%(b,i),0,A.cleared(Q.G(v,A.PAIR),[b],[q]))
            for i,v in enumerate(Q.GOOD6):save('six%02d%d'%(b,i),1,A.cleared(Q.G(v,A.PAIR),[b],[q]))
            q=Q.RESCUE[b]
            save('help%02d'%b,1,A.cleared(Q.G(255,(A.PUP,)),[b],[q]))
        else:
            q=Q.GOOD[b^k]^k
            save('all%02d'%b,1,A.cleared(Q.G(255,A.PAIR),[b],[q]))
    return g
def compile_exe(d):
    source=d/'generate.cpp'
    source.write_text(instrument(),encoding='utf8')
    exe=d/('generate.exe' if os.name=='nt' else 'generate')
    subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native','-I',str(ROOT),str(source),'-o',str(exe)],check=True)
    return exe
def main(d,selected):
    d.mkdir(exist_ok=True,parents=True)
    g=goals()
    (d/'positions.json').write_text(json.dumps(g),encoding='utf8')
    with tempfile.TemporaryDirectory(dir=d) as tmp:
        temp=Path(tmp)
        exe=compile_exe(temp)
        for name,(w,game) in g.items():
            if selected and not any(name.startswith(s) for s in selected):continue
            out=d/(name+'.raw')
            if out.exists():continue
            p=subprocess.run([str(exe),str(w),str(temp/'scratch'),str(temp/'record')],input=' '.join(map(str,[len(game)]+game)),text=True,stdout=subprocess.PIPE,check=True)
            (temp/'record').replace(out)
            print(name,p.stdout.strip(),out.stat().st_size,flush=True)
if __name__=='__main__':main(Path(sys.argv[1]).absolute(),sys.argv[2:])
