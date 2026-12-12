// Independent trace checker. No strategy search,
// no deadline pruning, no geometric assumptions about the child positions.
// Requires C++17 with GCC / Clang. The uncompressed certificate is stdin.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#endif
using namespace std;
using Mask=uint64_t;
using Family=vector<Mask>;
using Time=pair<int,int>;
struct CacheLine { Family edges; Time time; };
vector<CacheLine> memory;
constexpr bool light=false,onlyForced=false;
uint64_t rejected=0,steps=0;
uint64_t bytesRead=0,branches=0,links=0,nodes=0,advice=0,paired=0;
void check(bool b,const char*s){if(!b)throw runtime_error(s);}
int take(){
    int x=getchar();check(x!=EOF,"premature end of certificate");
    ++bytesRead;return x;
}
int sizeOf(Mask x){return __builtin_popcountll(x);}
Mask bit(int i){return Mask(1)<<i;}
int first(Mask x){check(x!=0,"empty set");return __builtin_ctzll(x);}
Mask all(const Family& F){Mask v=0;for(auto e:F)v|=e;return v;}

// Build a matching independently of the searcher's implementation.
// There are two left vertices per goal; 64 possible right vertices.
// Return exactly those cells reached by alternating paths from an
// unmatched left vertex. Verify a two-slot assignment on the exterior.
Mask decompose(const Family& f){
    array<int,64> owner;owner.fill(-1);
    int n=static_cast<int>(f.size());
    check(n<=120,"too many edges");
    array<unsigned char,240> found{};
    auto match=[&](auto&& self,int t,Mask& seen)->bool{
        Mask opts=f[t/2]&~seen;
        while(opts){
            int u=first(opts);seen|=bit(u);
            if(owner[u]<0||self(self,owner[u],seen)){owner[u]=t;return true;}
            opts&=~seen;
        }
        return false;
    };
    for(int t=0;t<n*2;t++){
        Mask seen=0;match(match,t,seen);
    }
    for(int t:owner)if(t>=0){
        check(!found[t],"matching used a slot twice");found[t]=1;
    }
    Mask reach=0;
    for(int t=0;t<n*2;t++)if(!found[t])reach|=f[t/2];
    Mask inspected=0;
    while(reach!=inspected){
        int u=first(reach^inspected);inspected|=bit(u);
        check(owner[u]>=0,"unmatched vertex in interior");
        reach|=f[owner[u]/2];
    }
    // Test the actual assigned cells. No maximality inference is needed.
    array<int,120> outside{};
    for(int u=0;u<64;u++)if(owner[u]>=0&&!(bit(u)&reach)){
        int e=owner[u]/2;
        check((f[e]&bit(u))!=0,"assigned cell not in goal");++outside[e];
    }
    for(int e=0;e<n;e++)if(f[e]&~reach)check(outside[e]==2,"uncovered exterior");
    return reach;
}

int simplify(Family& f){
    int count=0;
    while(!f.empty()){
        sort(f.begin(),f.end());
        Family g;
        Mask used=0,shared=0,required=0;
        for(auto e:f){
            check(sizeOf(e)>=2,"White has allowed an immediate loss");
            bool smaller=false;
            for(auto t:g)if((t&e)==t){smaller=true;break;}
            if(smaller)continue;
            g.push_back(e);shared|=e&used;used|=e;
            if(sizeOf(e)==2){
                check(!(required&e),"fork of two length-two goals");required|=e;
            }
        }
        Mask reserve=0;
        f.clear();
        for(auto e:g){
            Mask v=e&~shared;
            if(light ? (!(e&shared)&&(!onlyForced||sizeOf(e)==2)) : (sizeOf(v)>=2 || (v&&sizeOf(e)==2))){
                Mask x=v&-v;
                Mask y=(v^x)?(v^x)&-(v^x):e^x;
                check(x&&y&&!(reserve&(x|y)),"overlapping private pairs");
                reserve|=x|y;count++;
            }else f.push_back(e);
        }
        if(light)return count;
        if(reserve){
            for(auto&e:f)e&=~reserve;
            continue;
        }
        Mask interior=decompose(f);
        if(interior==used)return count;
        f.clear();
        for(auto e:g){
            if(e&~interior)++count;else f.push_back(e);
        }
    }
    return count;
}

// The hash is only an address. The full lists of relabeled edges must
// agree on every reuse, independently of the searcher's set ranking.
Mask colour(Mask x){
    x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
    return x^(x>>31);
}
size_t address(const Family& f,Mask used,Family& key){
    array<Mask,64> label{};
    for(int r=0;r<3;r++){
        array<Mask,64> sum{};
        for(auto edge:f){
            Mask v=0;
            if(!r)v=sizeOf(edge);
            else for(auto m=edge;m;m&=m-1)v+=label[first(m)];
            v=colour(v);
            for(auto m=edge;m;m&=m-1)sum[first(m)]+=v;
        }
        for(auto m=used;m;m&=m-1)label[first(m)]=colour(sum[first(m)]);
    }
    array<int,64> idx{};
    int len=0;
    for(Mask m=used;m;m&=m-1){idx[len]=first(m);++len;}
    sort(idx.begin(),idx.begin()+len,[&](int i,int j){
        return label[i]==label[j]?i<j:label[i]<label[j];
    });
    for(int i=0;i<len;i++)label[idx[i]]=bit(i);
    Mask total=0;
    key.reserve(f.size());
    for(Mask e:f){
        Mask v=0;
        for(auto m=e;m;m&=m-1)v|=label[first(m)];
        key.push_back(v);total+=colour(v);
    }
    sort(key.begin(),key.end());
    return total&(memory.size()-1);
}
Time extend(Time v,int r){return {v.first?v.first+r:0,v.second+r};}

Time replay(Family f){
    int skip=simplify(f);
    if(f.empty()){++paired;return {0,skip};}
    Mask used=all(f);
    Family key;
    size_t slot=address(f,used,key);
    int flag=take();
    if(!flag){
        ++links;
        check(key==memory[slot].edges,"reference not identical");
        return extend(memory[slot].time,skip);
    }
    check(flag==1,"bad marker");
    array<bitset<120>,64> inc{};
    array<Mask,64> mate{};
    for(int j=0;j<int(f.size());j++)for(Mask t=f[j];t;t&=t-1){
        int i=first(t);
        inc[i].set(j);
        if(sizeOf(f[j])==2)mate[i]=f[j]^bit(i);
    }
    Mask representatives=0;
    for(Mask t=used;t;t&=t-1){
        int i=first(t);
        bool redundant=false;
        for(Mask s=used;s;s&=s-1){
            int j=first(s);
            if((inc[i]&~inc[j]).none()&&(inc[i]!=inc[j]||j<i)){redundant=true;break;}
        }
        if(!redundant)representatives|=bit(i);
    }
    check(representatives!=0,"no attack");
    for(Mask t=used&~representatives;t;t&=t-1){
        bool justified=false;
        for(Mask s=representatives;s;s&=s-1)
            if((inc[first(t)]&~inc[first(s)]).none()){justified=true;break;}
        check(justified,"uncovered black move");
    }

    // A record terminated by 255 is NEVER a proof at its own root.  Its
    // completed descendants may still supply checked entries in memory.
    static constexpr int score[]={0,0,40,30,20,15,12,10};
    int val[64]={};
    for(auto e:f)for(auto p=e;p;p&=p-1)val[first(p)]+=score[sizeOf(e)];
    int K=0,Q=0;
    uint64_t played=0,nfree=0;
    for(Mask s=representatives;s;){
        int i=first(s);
        for(Mask t=s;t;t&=t-1)if(val[first(t)]>val[i])i=first(t);
        Mask black=bit(i);
        s^=black;
        ++played;if(!mate[i])++nfree;
        for(;;){
            int z=take();
            if(z==255){++rejected;return {-1,-1};}
            check(z<=64,"invalid response code");
            Mask white=mate[i];
            if(z)white=bit(z-1);
            else if(!white){
                int values[64],best=-1;
                std::copy(val,val+64,values);
                for(auto e:f)if(e&black){
                    int d=score[sizeOf(e)-1]-score[sizeOf(e)];
                    for(Mask t=e^black;t;t&=t-1)values[first(t)]+=d;
                }
                for(Mask t=used^black;t;t&=t-1)if(values[first(t)]>best){
                    best=values[first(t)];white=bit(first(t));
                }
            }
            check((white&used)&&!(white&black)&&sizeOf(white)==1,"illegal white move");
            check(!mate[i]||white==mate[i],"ignored forced response");
            Family child;child.reserve(f.size());
            for(Mask e:f)if(!(e&white))child.push_back(e&~black);
            ++steps;
            auto v=replay(std::move(child));
            if(v.first<0)continue;
            K=max(K,1+v.first);Q=max(Q,1+v.second);
            break;
        }
    }
    check(K<=Q&&2*Q<=sizeOf(used),"inconsistent clocks");
    ++nodes;branches+=played;advice+=nfree;
    memory[slot]={std::move(key),{K,Q}};
    return extend({K,Q},skip);
}

int main(int argc,char**argv){
#ifdef _WIN32
    _setmode(_fileno(stdin),_O_BINARY);
#endif
    try{
        check(argc==2,"usage: verify families.txt < stream.raw");
        ifstream input(argv[1]);check(input.good(),"missing goals");
        check(take()==113,"incorrect format");
        int bits=take();check(bits>=10&&bits<=24,"bad cache size");
        memory.resize(size_t(1)<<bits);
        int total=0;
        for(;;){
            input>>ws;if(input.eof())break;
            int n=0;input>>n;
            check(!input.fail()&&n>=1&&n<=120,"bad family length");
            Family family;
            for(int i=0;i<n;i++){
                Mask u=0;input>>u;check(!input.fail()&&sizeOf(u)>=1&&sizeOf(u)<=7,"bad edge");
                family.push_back(u);
            }
            auto v=replay(std::move(family));
            check(v.first>=0,"abandoned root");
            cout<<"OK "<<++total<<" k="<<v.first<<" q="<<v.second<<" nodes="<<nodes<<" branches="<<branches<<endl;
        }
        check(total>0,"no claims");
        check(getchar()==EOF&&!ferror(stdin),"extra bytes or I/O error");
        cout<<"PASS roots="<<total<<" nodes="<<nodes<<" black="<<branches<<" forced="<<branches-advice
            <<" references="<<links<<" leaves="<<paired<<" bytes="<<bytesRead<<" incomplete="<<rejected<<" steps="<<steps<<endl;
        return 0;
    } catch(const exception& e){
        cerr<<"REJECT byte "<<bytesRead<<": "<<e.what()<<endl;return 1;
    }
}

