// Standalone search and verification for Maker--Breaker game positions.
// Each transposition-table hit compares the actual family of residual sets.
// The digest selects a slot and has no role in deciding equality.
// Build with g++ -O3 -std=c++17 -march=native prove.cpp -o prove
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Build without -DNDEBUG
#endif
using namespace std;
using U=uint64_t;
int pc(U v){return __builtin_popcountll(v);}
int id(U v){return __builtin_ctzll(v);}
inline U low(U x){return x&-x;}
inline U cell(int i){return U(1)<<i;}
U mix64(U a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
struct Graph{
 U a[128];int n=0;
 U used=0,twice=0,both=0;
 void add(U e){assert(n<128);a[n++]=e;}
 void move(const Graph&g,U b,U w){
    n=0;
    for(int i=0;i<g.n;i++)if(!(w&g.a[i]))add(g.a[i]&~b);
 }
};
struct Engine{
 struct Order{int i,score;};
 static int order(U A,int *value,Order *out){
    int n=0;
    while(A){
        int i=id(A),j=n++;
        while(j>0&&out[j-1].score<value[i])out[j]=out[j-1],j--;
        out[j]={i,value[i]};A&=A-1;
    }
    return n;
 }
};
struct Fast {
 static constexpr int B=0,W=1,N=-1;
 struct Entry{ U h=0,k=0,s=0,end=0;int len=0; };
 // Sorted canonical copies of normalized families are kept in a circular arena.
 // No stale pointer is valid. Normalize by a translation of bit indices.
 U storeAt=0;
 vector<U> mem;
 bool equal(const Graph&g,int shift,const Entry&r)const{
   if(g.n!=r.len||r.end==0||r.end<=(U)g.n||storeAt>=r.end+mem.size()-g.n-1)return false;
   size_t end=(size_t)((r.end-1)%mem.size())+1;
   if(end<=(size_t)g.n)return false;
   const U *a=mem.data()+end-g.n-1;
   if(*a++!=(U)g.n)return false;
   U v[128];
   for(int j=0;j<g.n;j++)v[j]=g.a[j]>>shift;
   sort(v,v+g.n);
   return std::equal(v,v+g.n,a);
 }
 void save(const Graph&g,int shift,Entry&r,U h,U k,U s){
   size_t start=storeAt%mem.size();
   if(start+1+g.n>mem.size()){storeAt+=mem.size()-start;start=0;}
   U*a=mem.data()+start;
   *a++=g.n;
   for(int j=0;j<g.n;j++)a[j]=g.a[j]>>shift;
   sort(a,a+g.n);
   storeAt+=g.n+1;
   r={h,k,s,storeAt,g.n};
 }

 vector<Entry> table;U mask;
 U visits=0,tt=0,branch=0,early=0,killed=0;
 int opts;
 int coeff[10]={0,0,1024,430,195,65,30,15,7,4};
 int hit[10]={0,0,1000,600,250,85,35,17,8,4};
 Fast(int L,int opts=0):table(size_t(1)<<L),mask(table.size()-1),opts(opts){mem.resize(size_t(18)<<L);}
 void set(int i){
    if(i==1){
        for(int q=2;q<=9;q++)coeff[q]=hit[q]=2048>>q;
    }else if(i==2){
        int a[]={0,0,2200,820,342,125,40,12,6,3};
        for(int q=2;q<=9;q++){coeff[q]=a[q];hit[q]=q>2?a[q-1]-a[q]:a[q];}
    }else if(i==3){
        int a[]={0,0,6000,680,265,90,36,11,5,2};
        for(int q=2;q<=9;q++){coeff[q]=a[q];hit[q]=q>2?(q==3?960:a[q-1]-a[q]):a[q];}
    }else if(i==4){
        int a[]={0,0,700,600,330,120,52,17,6,2};
        for(int q=2;q<=9;q++){coeff[q]=a[q];hit[q]=q>2?(q==3?480:a[q-1]-a[q]):a[q];}
    }
 }
 // When a two-set has a private endpoint, the adversary can take the other endpoint,
 // forcing its private mate. Include both in the support of the lifted attack.
 int tidy(Graph&g,U&added,U&support){
   while(true){
      if(!g.n)return W;
      U a=0,b=0,p=0;int k=0;
      for(int i=0;i<g.n;i++){
        U e=g.a[i];if(!(e&(e-1))){support=e|added;return B;}
        bool drop=false;
        for(int j=0;j<k;){
          U r=g.a[j],t=r&e;
          if(t==r){drop=true;break;}
          if(t==e){g.a[j]=g.a[--k];continue;}
          j++;
        }
        if(!drop)g.a[k++]=e;
      }
      g.n=k;
      for(int i=0;i<g.n;i++){
        U e=g.a[i];b|=a&e;a|=e;
        if(pc(e)==2){
          if(p&e){
            for(int j=0;j<i;j++)if(pc(g.a[j])==2&&(e&g.a[j])){
              support=added|e|g.a[j];return B;
            }
            assert(false);
          }
          p|=e;
        }
      }
      g.used=a;g.twice=b;g.both=p;
      U priv=a^b;
      if(!priv)return N;
      k=0;U rem=0;
      for(int i=0;i<g.n;i++){
        U e=g.a[i],r=priv&e;
        if(r){
          if(r&(r-1))continue;
          if(pc(e)==2){rem|=e^r;added|=e;continue;}
        }
        g.a[k++]=e;
      }
      if(k==g.n)return N;
      g.n=k;
      if(rem)for(int i=0;i<k;i++)g.a[i]&=~rem;
   }
 }
 int kernel(Graph&g,U&added,U&support){
   for(;;){
      int t=tidy(g,added,support);
      if(t!=N)return t;
      if((opts&1)&&g.n*2>pc(g.used)+4&&pc(g.twice)*5>pc(g.used)*4)return N;
      U at[64],used=0,reach=0;
      auto aug=[&](auto&&self,U e,U&seen)->bool{
        if(U f=e&~used){
            U x=low(f);at[id(x)]=e;used|=x;return true;
        }
        for(U f=e&~seen;f;f=e&~seen){
            U x=low(f);seen|=x;
            if(self(self,at[id(x)],seen)){at[id(x)]=e;return true;}
        }
        return false;
      };
      for(int i=0;i<g.n;i++){
        for(int j=0;j<2;j++){
          U seen=reach;if(!aug(aug,g.a[i],seen))reach=seen;
        }
        if(reach==g.used)return N;
      }
      // Check that every removed edge actually owns two separate cells
      // outside the retained set. No assumption on maximality is needed.
      if(reach!=g.used){
          U allocated=0;
          for(int i=0;i<g.n;i++)if(g.a[i]&~reach){
             int cnt=0;
             for(U a=g.a[i]&used&~reach;a;a&=a-1)if(at[id(a)]==g.a[i]){
                 assert(!(allocated&low(a)));allocated|=low(a);cnt++;
             }
             assert(cnt==2);
          }
      }
      if(!reach)return W;
      int k=0;
      for(int i=0;i<g.n;i++)if(!(g.a[i]&~reach))g.a[k++]=g.a[i];
      assert(k<g.n);g.n=k;
   }
 }
 static inline int d(U x){return min(pc(x),9);}
 static inline U flip(U x){
   return ((x&0x1111111111111111ULL)<<3)|((x&0x2222222222222222ULL)<<1)|((x&0x4444444444444444ULL)>>1)|((x&0x8888888888888888ULL)>>3);
 }
 pair<U,U> hash(const Graph&g,int shift){
   U h=0x651e9715c6b8c578ULL,k=0x123456789abcdef0ULL;
   for(int i=0;i<g.n;i++){
      U y=mix64(g.a[i]>>shift);
      h+=y;k^=y*0x9E3779B97F4A7C15ull;
   }
   return {h,k};
 }
 int trial(Graph&g,U budget,U &support,int depth=0){
   branch++;U added=0;
   int t=kernel(g,added,support);if(t>=0)return t;
   int shift=id(g.used)&~3;
   auto [h,k]=hash(g,shift);
   auto&r=table[h&mask];
   if(r.h==h&&r.k==k&&equal(g,shift,r)){
      tt++;if(r.s){support=(r.s<<shift)|added;return B;}
      return W;
   }
   if(visits>=budget)return N;
   ++visits;
   U mates[64]={},inter[64];
   int base[64]={};
   for(U f=g.used;f;f&=f-1)inter[id(f)]=~U(0);
   for(int i=0;i<g.n;i++){
      U e=g.a[i];int q=d(e);
      for(U f=e;f;f&=f-1){
        int z=id(f);base[z]+=coeff[q];inter[z]&=e;
        if(q==2)mates[z]=e^low(f);
      }
   }
   U chosen=g.used;
   for(U f=g.used;f;f&=f-1){
     int z=id(f);U x=low(f);
     for(U v=inter[z]^x;v;v&=v-1)if(!(inter[id(v)]&x)||id(v)<z){chosen^=x;break;}
   }
   Engine::Order bl[64],wl[64];
   int nb=Engine::order(chosen,base,bl);assert(nb>0);
   // Every omitted move has a surviving dominating representative.
   for(U a=g.used^chosen;a;a&=a-1)assert(inter[id(a)]&chosen);
   // Optional reduction at the root: use a coordinate permutation only
   // when it sends the *actual* reduced family and live black move set to themselves.
   if(!depth&&(opts&16)){
     int r=1+(63-__builtin_clzll(g.used))/4;
     for(int a=1;a<=3;a++){
       auto map=[&](U e){
          U p=0;
          for(;e;e&=e-1){
             int j=id(e),x=j%4,y=j/4;
             if(a&1)x=3-x;
             if(a&2)y=r-1-y;
             p|=cell(4*y+x);
          }
          return p;
       };
       if(map(chosen)!=chosen)continue;
       bool ok=true;
       for(int i=0;i<g.n&&ok;i++)ok=find(g.a,g.a+g.n,map(g.a[i]))!=g.a+g.n;
       if(!ok)continue;
       U drop=0;
       for(U e=chosen;e;e&=e-1)if(map(low(e))<low(e))drop|=low(e);
       chosen^=drop;
     }
   }
   U pending=chosen;
   // For a complex position, look first for a cheap attack at *any* point.
   bool pre=(opts&2)&&g.n>=12&&budget-visits>1500;
   for(int cycle=pre?0:1;cycle<=1;cycle++){
    for(int p=0;p<nb;p++){
      int ib=bl[p].i;U b=cell(ib),m=mates[ib];if(!(pending&b))continue;
      U wset=m?m:(g.used^b);
      int nw;
      if(m){nw=1;wl[0]={id(m),0};}
      else{
         int v[64];memcpy(v,base,sizeof(v));
         for(int i=0;i<g.n;i++)if(g.a[i]&b){
            U e=g.a[i];int a=hit[d(e)];
            for(U f=e^b;f;f&=f-1)v[id(f)]+=a;
         }
         nw=Engine::order(wset,v,wl);
      }
      U core=b|m;
      bool unknown=false,white=false;
      U cap=cycle?budget:min(budget,visits+(g.n<23?U(10):U(80)));
      U left=wset;
      bool selective=cycle&&(!m)&&(opts&4)&&g.n>=14&&cap-visits>1200;
      for(int rep=selective?0:1;rep<=1;rep++){
        for(int j=0;j<nw;j++){
          U w=cell(wl[j].i);if(!(left&w))continue;
          if(!rep&&j>=3)break;
          Graph sub;sub.move(g,b,w);
          U sup=0;
          int x=trial(sub,rep?cap:min(cap,visits+U(80)),sup,depth+1);
          if(x==W){white=true;break;}
          if(x==N){
            if(rep){unknown=true;break;}
            continue;
          }
          if(!(opts&8))left&=sup;
          left&=~w;
          core|=sup;
          if(!left)break;
        }
        if(white||unknown||!left)break;
      }
      if(unknown){if(cycle)return N;continue;}
      if(white){
         pending&=~b;
         if(!depth&&(opts&32))cerr<<"handled "<<ib<<" left "<<pc(pending)<<" expanded "<<visits<<" calls "<<branch<<endl;
         continue;
      }
      assert((core&~g.used)==0);
      support=core|added;
      save(g,shift,r,h,k,core>>shift);if(!cycle)early++;return B;
    }
   }
   assert(pending==0);
   save(g,shift,r,h,k,0);return W;
 }
};

int main(int argc,char**argv){
  int L=argc>1?atoi(argv[1]):20;
  int opts=argc>2?atoi(argv[2]):3;
  assert(L>=8&&L<=23);
  Fast engine(L,opts);
  engine.set(argc>3?atoi(argv[3]):1);
  int n;U budget;
  while(cin>>n>>budget){
    Graph g;
    for(int i=0;i<n;i++){U e;cin>>e;assert(cin);g.add(e);}
    U a=engine.visits,b=engine.branch,q=engine.early,sup=0;
    int z=engine.trial(g,a+budget,sup);
    cout<<z<<" "<<engine.visits-a<<" "<<engine.branch-b<<" "<<engine.early-q<<" "<<(z==0?sup:0)<<endl;
  }
}
