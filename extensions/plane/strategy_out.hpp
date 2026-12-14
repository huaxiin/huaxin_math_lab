// Generate a postordered DAG. This file is not needed by the verifier.
// Temporary records include solved states abandoned during search.
// The backwards pass marks reachable keys, the forwards pass remaps edges.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <utility>
struct Writer {
    std::FILE* tmp=nullptr;
    uint32_t tag=0,count=0;
    std::vector<uint32_t> roots;
    std::vector<unsigned> openings;
    void begin(const char*path){
        tmp=std::fopen(path,"w+b");assert(tmp);
    }
    static unsigned char* put32(unsigned char*p,uint32_t v){
        for(int j=0;j<4;j++)*p++=(unsigned char)(v>>(8*j));
        return p;
    }
    static uint32_t take(const unsigned char*p){
        return uint32_t(p[0])|(uint32_t(p[1])<<8)|(uint32_t(p[2])<<16)|(uint32_t(p[3])<<24);
    }
    static void put64(unsigned char*p,uint64_t v){
        put32(p,(uint32_t)v);put32(p+4,(uint32_t)(v>>32));
    }
    void accept(uint64_t a,uint64_t f,uint64_t keys,const unsigned char*play,const uint32_t*child){
        unsigned char rec[400];put64(rec,a);put64(rec+8,f);
        unsigned char*p=rec+17;int k=0;
        for(uint64_t B=keys;B;B&=B-1){
            int b=__builtin_ctzll(B);
            assert(play[b]<64&&b!=play[b]&&(f>>play[b]&1)&&child[b]<=count);
            *p++=play[b]|(child[b]?128:0);
            if(child[b])p=put32(p,child[b]);
            k++;
        }
        rec[16]=(unsigned char)k;
        int len=(int)(p-rec);assert(len<380&&k);
        *p++=len&255;*p++=(len>>8)&255;
        assert(std::fwrite(rec,1,len+2,tmp)==(size_t)len+2);
        tag=++count;
        assert(count<300000000U);
    }
    void root(int b,int w){
        roots.push_back(tag);openings.push_back(b*64+w);
    }
#ifdef _WIN32
    static int jump(std::FILE*f,long long p){return _fseeki64(f,p,SEEK_SET);}
    static long long tell(std::FILE*f){return _ftelli64(f);}
#else
    static int jump(std::FILE*f,long long p){return fseeko(f,p,SEEK_SET);}
    static long long tell(std::FILE*f){return ftello(f);}
#endif
    void finish(const char*path){
        assert(!roots.empty());
        assert(std::fflush(tmp)==0);
        long long n=tell(tmp);assert(n>=0);
        std::vector<uint32_t> keep(1+count);
        for(auto u:roots)keep[u]=1;
        keep[0]=0;
        const unsigned block=1024u*1024u*4u;
        std::vector<unsigned char> buf(block+512);
        uint32_t index=count,num=0;
        long long end=n;
        while(end){
            auto start=std::max(0LL,end-block);
            int len=(int)(end-start);
            assert(jump(tmp,start)==0);
            assert(std::fread(buf.data(),1,len,tmp)==(size_t)len);
            while(len>=2){
                int sz=buf[len-2]+256*buf[len-1];
                if(sz+2>len)break;
                len-=sz+2;
                assert(index>=1&&sz>=18&&sz<=380);
                if(keep[index]){
                    ++num;
                    const unsigned char*p=buf.data()+len+17;
                    for(int j=0;j<buf[len+16];j++)if(*p++&128){
                        auto v=take(p);p+=4;assert(v>0&&v<index);keep[v]=1;
                    }
                    assert(p==buf.data()+len+sz);
                }
                --index;
            }
            assert(start+len<end);end=start+len;
        }
        assert(!index);
        std::fprintf(stderr,"records %u, used %u, temp %lld bytes\n",count,num,n);
        std::FILE*out=std::fopen(path,"wb");assert(out);
        auto integer=[&](uint32_t u){
            unsigned char a[4];put32(a,u);
            assert(std::fwrite(a,1,4,out)==4);
        };
        integer(num);
        uint32_t current=0;long long off=0;
        while(off<n){
            int len=(int)std::min((long long)block,n-off);
            assert(jump(tmp,off)==0);
            assert(std::fread(buf.data(),1,len,tmp)==(size_t)len);
            int j=0;
            while(j+400<=len||(off+len==n&&j<len)){
                auto*p=buf.data()+j;int k=p[16];
                auto*v=p+17;
                ++index;assert(index<=count);
                for(int l=0;l<k;l++)if(*v++&128){
                    if(keep[index]){
                        uint32_t q=take(v);assert(q<index&&q&&keep[q]);
                        put32(v,keep[q]);
                    }
                    v+=4;
                }
                int sz=(int)(v-p);
                assert(sz==v[0]+256*v[1]&&j+sz+2<=len);
                if(keep[index]){
                    keep[index]=++current;
                    assert(std::fwrite(p,1,sz,out)==(size_t)sz);
                }
                j+=sz+2;
            }
            assert(j>0);off+=j;
        }
        assert(current==num&&index==count);
        integer((uint32_t)roots.size());
        for(size_t i=0;i<roots.size();i++){
            integer(openings[i]);integer(keep[roots[i]]);
        }
        assert(!std::ferror(out));
        assert(std::fclose(out)==0);
        std::fclose(tmp);
    }
};
static Writer cert;
