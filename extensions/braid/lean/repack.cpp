// Index the union DAG once, then export each reachable sub-DAG in its
// original topological order. All outputs are untrusted data for White.lean.
#define REPLAY_ENCODING_ONLY
#include "../../mb-lean/compress.cpp"
#include <cstring>
#include <string>
using Byte=unsigned char;
struct Reader {
    static constexpr I page=1<<22;
    FILE* f;
    vector<Byte> buf;
    I start=0,limit=0,end=0;
    explicit Reader(const char* fn):f(fopen(fn,"rb")),buf(page+512){
        assert(f);
        assert(fseek(f,0,SEEK_END)==0);
        auto len=ftell(f);
        assert(len>0&&len<1000000000);end=I(len);
    }
    ~Reader(){fclose(f);}
    const Byte* at(I i){
        assert(i<end);
        if(i<start||i>=limit){
            start=i&~(page-1);limit=start+page;
            assert(fseek(f,start,SEEK_SET)==0);
            size_t len=min<size_t>(end-start,buf.size());
            assert(fread(buf.data(),1,len,f)==len);
        }
        return buf.data()+i-start;
    }
};
I word(const Byte*p){
    return I(p[0])|(I(p[1])<<8)|(I(p[2])<<16)|(I(p[3])<<24);
}
U wide(const Byte*p){return word(p)|(U(word(p+4))<<32);}
template<class F> int visit(const Byte* p,F f){
    int i=17;
    for(int j=0;j<p[16];j++){
        int code=p[i++];I k=0;
        if(code&128){k=word(p+i);i+=4;}
        f(j,code&127,k);
    }
    return i;
}

int main(int argc,char**argv){
    assert(argc==4);
    int first=stoi(argv[2]),last=stoi(argv[3]); // [first,last)
    assert(0<=first&&first<=last&&last<=36);
    U original[34];n=34;
    for(U &e:original){cin>>e;assert(cin&&e>0&&e<bit(36));}
    Reader file(argv[1]);I count=word(file.at(0));assert(count==8120022);
    vector<I> offset(count+1);vector<U> roots(count+1);
    I pos=4;U branches=0;
    for(I j=1;j<=count;j++){
        offset[j]=pos;
        const auto p=file.at(pos);assert(p[16]<=36);
        branches+=p[16];
        pos+=visit(p,[&](int,int w,I k){assert(w<36&&k<j);});
        assert(pos<file.end);
    }
    assert(pos+4+8*36==file.end&&word(file.at(pos))==36);
    int reply[36];I root[36]={};
    for(int x=0;x<36;x++){
        auto p=file.at(pos+4+8*x);I code=word(p),ref=word(p+4);
        int b=code/64,w=code%64;
        assert(b<36&&w<36&&b!=w&&!root[b]&&ref&&ref<=count);
        root[b]=ref;reply[b]=w;roots[ref]|=bit(b);
    }
    I sizes[36]={};U total=0;
    for(I j=count;j>0;j--){
        auto p=file.at(offset[j]);U a=roots[j];assert(a);
        visit(p,[&](int,int,I k){if(k)roots[k]|=a;});
        total+=pc(a);
        for(;a;a&=a-1)++sizes[ix(a)];
    }
    cout<<"DAG "<<count<<" "<<branches<<" total_in_openings "<<total<<endl;
    for(int b=0;b<36;b++)cout<<b<<":"<<sizes[b]<<" ";
    cout<<endl;
    vector<I> remap(count+1);
    for(int b=first;b<last;b++){
        int w=reply[b];
        string name="open"+to_string(b)+".dat";
        Tape t{fopen(name.c_str(),"wb")};assert(t.file);
        // Preserve the original target indices. Slots hit by White are
        // inactive below this opening. Fill them with harmless duplicates
        // of a surviving target. Lean checks the final refinement itself.
        U repl=0;
        for(U e:original)if(!(e&bit(w))){repl=e&~bit(b);break;}
        assert(repl);
        t.nat(n);
        for(int j=n;j-->0;){
            base[j]=original[j]&bit(w)?repl:(original[j]&~bit(b));
            t.nat(base[j]);
        }
        t.nat(sizes[b]);
        vector<Key> keys;keys.reserve(1+sizes[b]);keys.push_back({0,0});
        seenBranches=seenCalls=seenHints=0;
        Record r;
        for(I j=1;j<=root[b];j++)if(roots[j]&bit(b)){
            auto p=file.at(offset[j]);r.key={wide(p),wide(p+8)};
            assert(r.key.a<bit(n)&&!(r.key.f&(bit(b)|bit(w))));
            U used=0,many=0;
            for(U m=r.key.a;m;m&=m-1){
                U e=original[ix(m)];assert(!(e&bit(w)));
                e&=r.key.f;many|=e&used;used|=e;
            }
            r.moves=many;r.cnt=pc(many);assert(p[16]==r.cnt);
            visit(p,[&](int i,int y,I k){
                assert(!k||((roots[k]&bit(b))&&remap[k]));
                r.w[i]=y;r.kids[i]=k;
            });
            encode(t,r,keys,remap);
            remap[j]=I(keys.size());keys.push_back(r.key);
        }
        I k=remap[root[b]];assert(k==sizes[b]);
        Graph s,g;s.init(keys[k]);g.init({bit(n)-1,~U(0)});
        Hints h;h.prepare(s,g,0,0);t.nat(k);h.send(t);
        long bytes=ftell(t.file);assert(fclose(t.file)==0);
        cout<<"PACKED "<<b<<" "<<w<<" "<<k<<" "<<seenBranches<<" "<<bytes<<endl;
    }
}
