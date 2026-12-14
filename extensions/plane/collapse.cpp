// Merge literal duplicate subproofs. Only exact (A,F) equality allows reuse.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <vector>
#include <cstdint>
#include <cstdlib>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using U=uint64_t;
using I=uint32_t;
struct State{U a,f;};
struct Packet{
    unsigned char c[430];
    U get64(int j){U v=0;for(int i=7;i>=0;i--)v=(v<<8)|c[j+i];return v;}
    I get32(int j){I v=0;for(int i=3;i>=0;i--)v=(v<<8)|c[j+i];return v;}
    void put(int j,I v){for(int i=0;i<4;i++)c[j+i]=(unsigned char)(v>>(8*i));}
    void read(FILE*f,int j,int n){assert(n>=0&&j+n<=430&&fread(c+j,1,n,f)==(size_t)n);}
    void write(FILE*f,int j,int n){assert(fwrite(c+j,1,n,f)==(size_t)n);}
    I number(FILE*in){read(in,0,4);return get32(0);}
    void number(FILE*out,I x){put(0,x);write(out,0,4);}
};
inline U digest(U a,U f){
    U u=a+f*0x9e3779b97f4a7c15ULL;
    u^=u>>30;u*=0xbf58476d1ce4e5b9ULL;u^=u>>27;u*=0x94d049bb133111ebULL;return u^(u>>31);
}
int main(int argc,char**argv){
    assert(argc>=3);
    FILE*fin=fopen(argv[1],"rb");FILE*fout=fopen(argv[2],"wb");assert(fin&&fout);
    int L=argc>3?atoi(argv[3]):24;
    Packet p;I n=p.number(fin);
    p.number(fout,0);
    vector<I>d(n+1),t(1u<<L);
    vector<State>s;s.reserve(min((I)(t.size()/2+800000),n+1));s.push_back({0,0});
    for(I i=1;i<=n;i++){
        p.read(fin,0,17);U a=p.get64(0),f=p.get64(8);
        I j=digest(a,f)&(t.size()-1);
        while(t[j]&&(s[t[j]].a!=a||s[t[j]].f!=f))j=(j+1)&(t.size()-1);
        bool fresh=!t[j];
        if(fresh){
            assert(s.size()<t.size()-1);t[j]=(I)s.size();s.push_back({a,f});
        }
        d[i]=t[j];int k=17;
        for(int r=p.c[16];r;r--){
            p.read(fin,k,1);
            if(p.c[k++]&128){
                p.read(fin,k,4);I u=p.get32(k);assert(u<i&&u>0);
                p.put(k,d[u]);k+=4;
            }
        }
        if(fresh)p.write(fout,0,k);
    }
    I n0=p.number(fin);p.number(fout,n0);
    for(I i=1;i<=n0;i++){
        I r=p.number(fin),v=p.number(fin);assert(v<=n);
        p.number(fout,r);p.number(fout,d[v]);
    }
    assert(fgetc(fin)==EOF&&!ferror(fin));fclose(fin);
    assert(!fseek(fout,0,SEEK_SET));p.number(fout,(I)s.size()-1);
    assert(fclose(fout)==0);
    printf("Merged %u records into %u distinct positions\n",n,(I)s.size()-1);
}
