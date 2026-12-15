// Produce UNTRUSTED post-order witnesses for the Lean checker. No FFI.
// A node stores active target indices and the live cells, then answers
// (White) or the chosen move and a covering set of children (Black).
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <vector>
struct Ancestors {
    struct Step {uint64_t a,f,b;};
    Step steps[32]; int n=0;
    void push(uint64_t a,uint64_t f,uint64_t b){
        assert(n<32); steps[n++]={a,f,b};
    }
};
struct Stream {
    using Mask=uint64_t;
    using Id=uint32_t;
    int side;
    Id top=0,count=0;
    const Mask *edges=nullptr;
    std::FILE* scratch;
    const char *dest;
    static int ix(Mask u){assert(u);return __builtin_ctzll(u);}
    static unsigned char* put(unsigned char*p,Id v){
        for(int j=0;j<4;j++)*p++=(unsigned char)(v>>(8*j));
        return p;
    }
    static Id get(const unsigned char*p){
        return Id(p[0])|(Id(p[1])<<8)|(Id(p[2])<<16)|(Id(p[3])<<24);
    }
    void begin(const char *src,const char *out,int who){
        side=who;dest=out;count=top=0;
        scratch=std::fopen(src,"w+b");assert(scratch);
    }
    void write(Mask a,Mask f,Mask moves,const unsigned char *w,const Id *child){
        unsigned char buf[512],*p=buf;
        auto send=[&](Mask x){p=put(p,(Id)x);p=put(p,Id(x>>32));};
        send(a);send(f);send(moves);
        for(Mask u=moves;u;u&=u-1){
            int i=ix(u);
            if(w){assert(w[i]<64&&w[i]!=i);*p++=w[i];}
            assert(child[i]<=count);p=put(p,child[i]);
        }
        unsigned len=unsigned(p-buf);assert(len<508);
        *p++=len&255;*p++=len>>8;
        assert(std::fwrite(buf,1,len+2,scratch)==len+2);
        top=++count;assert(top<1000000000U);
    }
    void white(Mask a,Mask f,Mask chosen,const unsigned char*w,const Id *children){
        if(side==1)write(a,f,chosen,w,children);
    }
    void black(Mask a,Mask f,Mask sup,Mask b,Mask slots,const Id *children){
        if(side!=0)return;
        Mask keep=0;
        for(Mask v=a;v;v&=v-1)if(!(edges[ix(v)]&f&~sup))keep|=v&-v;
        assert(keep);
        // Store the chosen black cell as the first of the payload bytes.
        unsigned char buf[512],*p=buf;
        auto send=[&](Mask x){p=put(p,(Id)x);p=put(p,Id(x>>32));};
        send(keep);send(f&sup);*p++=b?ix(b):0;*p++=__builtin_popcountll(slots);
        for(Mask v=slots;v;v&=v-1){
            auto j=children[ix(v)];
            assert(j>0&&j<=count);p=put(p,j);
        }
        unsigned len=unsigned(p-buf);
        *p++=len&255;*p++=len>>8;
        assert(std::fwrite(buf,1,len+2,scratch)==len+2);
        top=++count;assert(top<1000000000U);
    }
    void wrap(const Ancestors&chain,Mask sup){
        if(side!=0)return;
        for(int i=chain.n-1;i>=0;--i){
            auto r=chain.steps[i];black(r.a,r.f,sup,r.b,1,&top);
        }
    }
#ifdef _WIN32
    static int jump(std::FILE*f,long long p){return _fseeki64(f,p,SEEK_SET);}
    static long long tell(std::FILE*f){return _ftelli64(f);}
#else
    static int jump(std::FILE*f,long long p){return fseeko(f,p,SEEK_SET);}
    static long long tell(std::FILE*f){return ftello(f);}
#endif
    void finish(){
        assert(std::fflush(scratch)==0);
        auto n=tell(scratch);assert(n>=0&&top==count);
        std::vector<Id> target(1+count); if(top)target[top]=1;
        const unsigned block=1u<<21;
        std::vector<unsigned char> buf(block+512);
        Id k=count,reachable=0;
        auto scan=[&](unsigned char*p,bool emit){
            unsigned char *v;
            int l;
            if(side){l=__builtin_popcount(get(p+16))+__builtin_popcount(get(p+20));v=p+24;}
            else{l=p[17];v=p+18;}
            for(int j=0;j<l;j++){
                if(side)v++;
                Id z=get(v);
                if(z&&target[k]){
                    assert(z<k);
                    if(emit){assert(target[z]);put(v,target[z]);}
                    else target[z]=1;
                }
                v+=4;
            }
            int len=int(v-p);assert(v[0]+256*v[1]==len);return len;
        };
        long long end=n;
        while(end){
            auto start=std::max(0LL,end-block);
            int len=int(end-start);assert(jump(scratch,start)==0);
            assert(std::fread(buf.data(),1,len,scratch)==(size_t)len);
            while(len>=2){
                int sz=buf[len-2]+256*buf[len-1];if(sz+2>len)break;
                len-=sz+2;assert(k&&sz>=18&&sz<508);
                if(target[k]){++reachable;assert(scan(buf.data()+len,false)==sz);}
                --k;
            }
            assert(start+len<end);end=start+len;
        }
        assert(!k);
        std::FILE*out=std::fopen(dest,"wb");assert(out);
        unsigned char c[4];put(c,reachable);assert(std::fwrite(c,1,4,out)==4);
        long long offset=0;Id used=0;
        while(offset<n){
            int len=int(std::min((long long)block,n-offset));
            assert(jump(scratch,offset)==0);
            assert(std::fread(buf.data(),1,len,scratch)==(size_t)len);
            int j=0;
            while(j+512<=len||(offset+len==n&&j<len)){
                auto*p=buf.data()+j;++k;assert(k<=count);
                int sz=scan(p,true);
                if(target[k]){target[k]=++used;assert(std::fwrite(p,1,sz,out)==(size_t)sz);}
                j+=sz+2;
            }
            assert(j);offset+=j;
        }
        assert(used==reachable&&k==count);
        assert(std::fclose(out)==0);assert(std::fclose(scratch)==0);
        std::cout<<count<<" "<<used<<" "<<n<<std::endl;
    }
};
static Stream trace;
