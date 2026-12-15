// Compact an untrusted White strategy to ASCII. No axiom about this code
// or the search engine is used in the game proofs.
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
U bit(int k){return U(1)<<k;}
int pc(U m){return __builtin_popcountll(m);}
int ix(U m){assert(m);return __builtin_ctzll(m);}
int hi(U m){assert(m);return 63-__builtin_clzll(m);}
U top(U m){return bit(hi(m));}
U low(U m){return m&-m;}
U mix(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Key{U a,f;};
struct Record{
    Key key;U moves;
    int cnt;
    unsigned char w[64]; I kids[64];
    void get(FILE*in){
        assert(fread(&key,8,2,in)==2&&fread(&moves,8,1,in)==1);
        cnt=pc(moves);assert(cnt);
        unsigned char buf[330];assert(fread(buf,5,cnt,in)==(size_t)cnt);
        for(int j=0;j<cnt;j++){
            w[j]=buf[5*j];I id=0;for(int k=4;k>0;k--)id=id*256+buf[5*j+k];
            kids[j]=id;
        }
    }
};
struct Tape{
    FILE*file;
    void oct(int n){assert(n>=0&&n<64);assert(fputc(n+33,file)!=EOF);}
    void nat(U n){while(n>=32){oct(32+(n&31));n>>=5;}oct((int)n);}
};
U base[64];int n;
U through[64];
struct Graph {
    U e[64],used;int cnt=0;
    void init(Key k){
        cnt=0;used=0;
        while(k.a){
            U v=base[hi(k.a)]&k.f;k.a^=top(k.a);
            e[cnt++]=v;used|=v;
        }
    }
    bool covers(U a)const{
        for(int j=0;j<cnt;j++)if(!(e[j]&~a))return true;
        return false;
    }
};
struct Hints{
    U diff=0;
    unsigned char cells[64];int size=0;
    bool pack(const Graph&s,const Graph&g,U b,U w,U *ps,int np){
        U used=s.used,chosen[32];int m=0;diff=0;size=0;
        for(int j=0;j<g.cnt;j++){
            if(g.e[j]&w)continue;
            U e=g.e[j]&~b;
            bool ok=false;
            for(int i=0;i<m;i++)if(!(chosen[i]&~e)){ok=true;break;}
            if(ok||s.covers(e))continue;
            U u=e&~used;
            if(!u||!(u&(u-1)))return false;
            U a=top(u);U greedy=a|top(u^a);
            U p=greedy;
            if(ps){
                p=0;
                for(int i=0;i<np;i++)if(!(ps[i]&~u)){p=ps[i];break;}
                if(!p)return false;
                if(p!=greedy){
                    diff|=bit(m);
                    cells[size++]=hi(p);cells[size++]=ix(p);
                }
            }
            chosen[m++]=p;used|=p;
        }
        return true;
    }
    // Allocate distinct cells to the remaining minimal requests.
    U pending[64],answer[32];
    int count,got;
    bool attempt(U taken,U keep,int place){
        if(!keep){got=place;return true;}
        if(place>=32)return false;
        int len=100;U best=0;
        for(U t=keep;t;t&=t-1){
            U u=pending[ix(t)]&~taken;int k=pc(u);
            if(k<2)return false;
            if(k<len){len=k;best=u;}
        }
        for(U x=best;x;x^=top(x))for(U y=x^top(x);y;y^=top(y)){
            U p=top(x)|top(y);answer[place]=p;U rest=keep;
            for(U t=keep;t;t&=t-1)if(!(p&~pending[ix(t)]))rest^=low(t);
            if(attempt(taken|p,rest,place+1))return true;
        }
        return false;
    }
    void prepare(const Graph&s,const Graph&g,U b,U w){
        if(pack(s,g,b,w,nullptr,0))return;
        count=0;
        for(int j=0;j<g.cnt;j++){
            if(g.e[j]&w)continue;
            U e=g.e[j]&~b;
            if(s.covers(e))continue;
            U u=e&~s.used;assert(pc(u)>=2);
            bool skip=false;
            for(int i=0;i<count;){
                U t=u&pending[i];if(t==pending[i]){skip=true;break;}
                if(t==u){pending[i]=pending[--count];continue;}
                i++;
            }
            if(!skip)pending[count++]=u;
        }
        assert(count<64);
        assert(attempt(0,bit(count)-1,0));
        assert(pack(s,g,b,w,answer,got));
    }
    void send(Tape&t){
        t.nat(diff);for(int j=0;j<size;j++)t.oct(cells[j]);
    }
};
U seenBranches=0,seenCalls=0,seenHints=0;
void encode(Tape&t,Record&r,const vector<Key>&keys,const vector<I>&remap){
    Graph g;g.init(r.key);
    t.nat(r.key.a);t.nat(r.key.f);t.nat(r.cnt);
    int j=0;
    for(U m=r.moves;m;m&=m-1,j++){
        I k=remap[r.kids[j]];int w=r.w[j];
        t.oct(ix(m));t.oct(w);
        t.nat(k);
        Graph s;s.init(keys[k]);
        Hints h;h.prepare(s,g,low(m),bit(w));h.send(t);
        ++seenBranches;seenCalls+=k!=0;seenHints+=h.size/2;
    }
}
#ifndef REPLAY_ENCODING_ONLY
int main(int argc,char**argv){
    assert(argc==3);cin>>n;assert(0<n&&n<=64);
    for(int j=0;j<n;j++){cin>>base[j];assert(cin);}
    FILE*in=fopen(argv[1],"rb");assert(in);
    Tape t{fopen(argv[2],"wb")};assert(t.file);
    // collect in Lean reverses its input.
    t.nat(n);for(int j=n;j-->0;)t.nat(base[j]);
    unsigned char header[4];assert(fread(header,1,4,in)==4);
    I count=0;for(int j=4;j>0;j--)count=count*256+header[j-1];
    I L=8;while((1u<<L)<count+count/3)++L;
    vector<I> table(1u<<L),remap(count+1);
    vector<Key> keys;keys.push_back({0,0});
    Record r;
    for(I i=1;i<=count;i++){
        r.get(in);
        Key k=r.key;I pos=mix(k.a+U(0x9e3779b97f4a7c15ULL)*k.f)&(table.size()-1);
        while(table[pos]&&(keys[table[pos]].a!=k.a||keys[table[pos]].f!=k.f))
           pos=(pos+1)&(table.size()-1);
        if(!table[pos]){table[pos]=keys.size();keys.push_back(k);}
        remap[i]=table[pos];
    }
    assert(fgetc(in)==EOF);rewind(in);assert(fread(header,1,4,in)==4);
    t.nat(keys.size()-1);
    I used=0;
    for(I i=1;i<=count;i++){
        r.get(in);
        if(remap[i]<=used)continue;
        ++used;assert(remap[i]==used);
        encode(t,r,keys,remap);
    }
    Graph empty,g;empty.init({0,0});g.init({n==64?~U(0):bit(n)-1,~U(0)});
    Graph s;s.init(keys[remap[count]]);
    Hints h;h.prepare(s,g,0,0);
    t.nat(remap[count]);h.send(t);
    assert(fclose(in)==0&&fclose(t.file)==0);
    cout<<count<<" "<<used<<" "<<seenBranches<<" "<<seenCalls<<" "<<seenHints<<endl;
}
#endif
