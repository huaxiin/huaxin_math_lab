// Replay only. One recommendation on an unforced move. No strategy search,
// no deadline pruning, no geometric assumptions about the child positions.
// Requires C++17 with GCC / Clang. The uncompressed certificate is stdin.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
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
bool light=false,onlyForced=false;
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

Family initial(int height){
    Family f;
    auto putLine=[&](int x,int y,int dx,int dy,int n){
        Mask edge=0;
        for(int t=0;t<n;t++){
            int i=x+dx*t,j=y+dy*t;
            check(0<=i&&i<4&&0<=j&&j<height,"bad geometry");
            edge|=bit(j*4+i);
        }
        f.push_back(edge);
    };
    for(int y=0;y<height;y++){
        putLine(0,y,1,0,4);
        if(y+4<=height){
            putLine(0,y,1,1,4);
            putLine(3,y,-1,1,4);
        }
        if(y+7<=height)for(int x=0;x<4;x++)putLine(x,y,0,1,7);
    }
    for(int x=0;x<4;x++)putLine(x,0,0,1,4);
    putLine(2,0,-1,1,3);putLine(1,0,1,1,3);putLine(1,0,-1,1,2);
    return f;
}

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
    if(light&&flag==3){check(!decompose(f),"invalid matching claim");++paired;return {0,skip+int(f.size())};}
    if(light&&(flag==4||flag==5)){
        int count=take();check(count>=1&&2*count<=sizeOf(used),"bad table length");
        Family pairs;Mask occ=0;
        for(int i=0;i<count;i++){
            int u=take(),v=take();
            check(u<v&&v<64,"bad endpoints");
            Mask p=bit(u)|bit(v);
            check(!(p&occ)&&!(p&~used),"overlapping or unavailable pair");
            occ|=p;pairs.push_back(p);
        }
        for(Mask e:f){
            bool hit=false;
            for(Mask p:pairs)if(!(p&~e))hit=true;
            check(hit,"uncovered target in paired table");
        }
        if(flag==4){++paired;return {0,skip+count};}
    }
    ++nodes;
    check(flag==1||(light&&(flag==2||flag==5)),"bad node marker");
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
    int K=0,Q=0;
    for(Mask s=representatives;s;s&=s-1){
        ++branches;
        int i=first(s);Mask black=bit(i),white=mate[i];
        if(!white){
            ++advice;
            int z=take();check(z<=64,"invalid response code");
            if(z)white=bit(z-1);
            else{
                // Code 0 abbreviates one deterministic recommendation.
                // Its quality is irrelevant: the resulting play is verified.
                static constexpr int score[]={0,0,40,30,20,15,12,10};
                int values[64]={},best=-1;
                for(auto e:f){
                    auto u=e&~black;
                    int x=score[sizeOf(u)];
                    for(;u;u&=u-1)values[first(u)]+=x;
                }
                for(Mask t=used^black;t;t&=t-1)if(values[first(t)]>best){
                    best=values[first(t)];white=bit(first(t));
                }
            }
        }
        check((white&used)&&!(white&black)&&sizeOf(white)==1,"illegal white move");
        Family child;child.reserve(f.size());
        for(Mask e:f)if(!(e&white))child.push_back(e&~black);
        auto v=replay(std::move(child));
        K=max(K,v.first+1);Q=max(Q,v.second+1);
    }
    if(flag==5){check(K==1,"nonpersistent table");K=0;}
    if(flag==2){check(K==1&&!decompose(f),"invalid persistent pairing");K=0;}
    check(K<=Q&&2*Q<=sizeOf(used),"inconsistent clocks");
    memory[slot]={std::move(key),{K,Q}};
    return extend({K,Q},skip);
}

int main(int argc,char**argv){
#ifdef _WIN32
    _setmode(_fileno(stdin),_O_BINARY);
#endif
    try{
        check(argc>=4&&(argc-4)%2==0,"usage: replay H K Q [b1 w1 ...] < raw_certificate");
        int h=atoi(argv[1]),k=atoi(argv[2]),q=atoi(argv[3]);
        check(4<=h&&h<=16,"bad height");
        int bits=take();if(bits>=64){onlyForced=true;bits-=32;}if(bits>=32){light=true;bits-=32;}check(bits>=10&&bits<=23,"bad cache size");
        memory.resize(size_t(1)<<bits);
        Time v{0,0};
        if(argc==4)v=replay(initial(h));
        else{
            for(int i=4;i<argc;i+=2){
                int b=atoi(argv[i]),w=atoi(argv[i+1]);
                check(0<=b&&b<4*h&&0<=w&&w<4*h&&b!=w,"bad opener");
                Family child;
                for(auto e:initial(h))if(!(e&bit(w)))child.push_back(e&~bit(b));
                auto t=replay(std::move(child));
                v.first=max(v.first,t.first+1);v.second=max(v.second,t.second+1);
            }
            cout<<"Restricted to "<<(argc-4)/2<<" prescribed opening replies. ";
        }
        check(v.first<=k&&v.second<=q,"deadline missed");
        check(getchar()==EOF&&!ferror(stdin),"extra bytes or I/O error");
        cout<<"PASS C"<<h<<" k="<<v.first<<" q="<<v.second
            <<" nodes="<<nodes<<" black="<<branches<<" forced="<<branches-advice
            <<" references="<<links<<" leaves="<<paired<<" bytes="<<bytesRead<<endl;
        return 0;
    } catch(const exception& e){
        cerr<<"REJECT byte "<<bytesRead<<": "<<e.what()<<endl;return 1;
    }
}

