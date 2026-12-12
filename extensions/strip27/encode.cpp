// Verification by deterministic recursion on literal finite hypergraphs.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
const int EMAX=144;
const int WHITE=1,BLACK=0,UNKNOWN=-1;
inline int pc(U x){return __builtin_popcountll(x);}
inline int id(U x){return __builtin_ctzll(x);}
inline U cell(int x){return U(1)<<x;}
inline U low(U x){return x&-x;}
inline U mix64(U a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}

struct Config{
 int weight[12]={};
 int hit[12]={};
 int whadjust=0,vertex=0;
 void choose(int a,int b,int c,int d,int e,int f,int g){
    weight[2]=a;weight[3]=b;weight[4]=c;weight[5]=d;weight[6]=e;weight[7]=f;
    hit[2]=a;
    for(int i=3;i<=7;i++)hit[i]=g==0?weight[i]:g>0?g*weight[i]/100:weight[i-1]-weight[i];
 }
} conf;

struct Graph{
 U a[EMAX];int n=0;
 U used=0,twice=0,both=0;
 Graph()=default;
 Graph(const Graph&g):n(g.n),used(g.used),twice(g.twice),both(g.both){memcpy(a,g.a,n*8);}
 Graph&operator=(const Graph&g){n=g.n;used=g.used;twice=g.twice;both=g.both;memcpy(a,g.a,n*8);return *this;}
 void add(U e){assert(n<EMAX);a[n++]=e;}
 void move(const Graph&g,U b,U w){
  n=0;for(int i=0;i<g.n;i++)if(!(g.a[i]&w))a[n++]=g.a[i]&~b;
 }
 // Remove supersets, reserve private pairs. Optional initial sort when input not canonical.
 int tidy(int& reservedPairs){
  for(;;){
   if(n==0)return WHITE;
   int k=0;used=twice=both=0;
   for(int i=0;i<n;i++){
    U e=a[i];
    if(!(e&(e-1)))return BLACK;
    bool drop=false;
    for(int j=0;j<k;) {
      U r=a[j],s=r&e;
      if(s==r){drop=true;break;}
      if(s==e){a[j]=a[--k];continue;}
      ++j;
    }
    if(!drop)a[k++]=e;
   }
   n=k;
   for(int i=0;i<n;i++){
    U e=a[i];twice|=used&e;used|=e;
    if(pc(e)==2){if(e&both)return BLACK;both|=e;}
   }
   U priv=used^twice;
   if(!priv)return UNKNOWN;
   k=0;U reserved=0;
   for(int i=0;i<n;i++){
    U e=a[i];int t=pc(e&priv);
    if(t>=2){reservedPairs++;continue;}
    if(t&&pc(e)==2){reservedPairs++;reserved|=(e&twice);continue;}
    a[k++]=e;
   }
   if(k==n)return UNKNOWN;
   n=k;
   if(reserved)for(int i=0;i<n;i++)a[i]&=~reserved;
  }
 }
 // Decompose by all bipolar matching obstructions at once.
 // Assign two copies of each edge to independent cells. The alternating
 // search from unmatched copies leaves a matchable exterior.
 int kernel(int& reservedPairs){
  for(;;){
   int t=tidy(reservedPairs);if(t!=UNKNOWN)return t;
   U at[64]={}; // the mask at the slot matched to each cell
   U occupied=0,reachable=0;
   auto augment=[&](auto&& self,U g,U& seen)->bool{
     U f=g&~occupied;
     if(f){U x=low(f);at[id(x)]=g;occupied|=x;return true;}
     for(U m=g&~seen;m;m=g&~seen){
       U x=low(m);seen|=x;
       if(self(self,at[id(x)],seen)){at[id(x)]=g;return true;}
     }
     return false;
   };
   for(int i=0;i<n;i++)for(int j=0;j<2;j++){
     U seen=reachable;
     if(!augment(augment,a[i],seen))reachable=seen;
   }
   if(!reachable){assert(pc(occupied)==2*n);reservedPairs+=n;return WHITE;}
   if(reachable==used)return UNKNOWN;
   int k=0;for(int i=0;i<n;i++)if(!(a[i]&~reachable))a[k++]=a[i];
   assert(k<n&&pc(occupied&~reachable)==2*(n-k));reservedPairs+=n-k;n=k;
  }
 }
 void canonical(){
  sort(a,a+n);
 }
 vector<U> list()const{return vector<U>(a,a+n);}
 // Black need only choose one representative of each maximal incidence set.
 U options(int score[],U mates[])const{
  U inter[64];
  for(U m=used;m;m&=m-1){int i=id(m);score[i]=0;mates[i]=0;inter[i]=~U(0);}
  for(int j=0;j<n;j++){
    U e=a[j];int c=pc(e);int v=conf.weight[c];
    for(U m=e;m;m&=m-1){
     int i=id(m);score[i]+=v;inter[i]&=e;
     if(c==2)mates[i]=e^low(m);
    }
  }
  U chosen=0;
  for(U m=used;m;m&=m-1){
    int i=id(m);U s=inter[i]^low(m);
    bool weak=false;
    for(U q=s;q;q&=q-1)if(!(inter[id(q)]&low(m))||id(q)<i){weak=true;break;}
    if(!weak)chosen|=low(m);
  }
  return chosen;
 }
};


// A successful branch always emits an exact-check obligation. Fingerprints 
// here are used only to generate advice. They are not proof of identity.
struct Key{U bucket=0,tag=0;};
struct Trail{
 FILE*stream;
 U written=0;
 vector<unsigned char> pending;
 U position()const{return written+pending.size();}
 void put(int code){assert(code>=0&&code<=255);pending.push_back(code);}
 bool rollback(U x){
   if(x<written)return false;
   assert(x<=position());pending.resize(size_t(x-written));return true;
 }
 void commit(){
   if(!pending.empty()){
     size_t z=fwrite(pending.data(),1,pending.size(),stream);assert(z==pending.size());
     written+=pending.size();pending.clear();
   }
 }
};
struct Engine{
 vector<U>positive,negative;
 U mask,visits=0,normal=0,hits=0,defined=0,tries=0,aborted=0,limit;
 int iso=3,mode=0;
 Trail out;
 Engine(int bits,FILE*f,U lim):positive(U(1)<<bits),negative(U(1)<<bits),mask(positive.size()-1),limit(lim){
    out.stream=f;out.put(113);out.put(bits);out.commit();
 }
 void canon(const Graph&g,Key& k)const{
  // Vertex signatures only choose a relabeling. Even equal incomplete
  // refinements do not imply equality of the actual lists of hyperedges.
  U c[64]={},e[EMAX],z[64];
  U pool=g.used;
  int q=0;
  for(U p=pool;p;p&=p-1)z[q++]=id(p);
  int depth=iso;
  for(int r=0;r<depth;r++){
    for(int j=0;j<g.n;j++){
      U y=0;
      if(r==0)y=pc(g.a[j]);
      else for(U p=g.a[j];p;p&=p-1)y+=c[id(p)];
      e[j]=mix64(y);
    }
    for(int i=0;i<q;i++)c[z[i]]=0;
    for(int j=0;j<g.n;j++)for(U p=g.a[j];p;p&=p-1)c[id(p)]+=e[j];
    for(int i=0;i<q;i++)c[z[i]]=mix64(c[z[i]]);
  }
  for(int i=1;i<q;i++){
    U a=z[i];int j=i;
    while(j&&c[z[j-1]]>c[a]){z[j]=z[j-1];j--;}
    z[j]=a;
  }
  for(int i=0;i<q;i++)c[z[i]]=cell(i);
  for(int j=0;j<g.n;j++){
    U y=0;for(U t=g.a[j];t;t&=t-1)y|=c[id(t)];
    k.bucket+=mix64(y);k.tag+=mix64(y+0x6d4ff8dbf58c192bULL);
  }
  if(k.tag==0)k.tag=1;
 }
 struct Order{
  int i; int score;
  bool operator<(const Order &r)const{return score>r.score;}
 };
 static int order(U set,int score[],Order ls[]){
  int n=0;for(;set;set&=set-1){int i=id(set);ls[n++]={i,score[i]};}
  // Stable tie order in coordinate order.
  for(int i=1;i<n;i++){
    auto q=ls[i];int k=i;
    while(k&&ls[k-1].score<q.score){ls[k]=ls[k-1];--k;}
    ls[k]=q;
  }
  return n;
 }

 bool solve(Graph&g,int depth=0){
  ++normal;
  int pairs=0;
  int term=g.kernel(pairs);
  if(term!=UNKNOWN)return term==WHITE;
  Key key;
  canon(g,key);
  U q=key.bucket&mask;
  if(positive[q]==key.tag){++hits;out.put(0);return true;}
  if(negative[q]==key.tag)return false;
  if(++visits>limit){cerr<<"limit "<<visits<<endl;exit(4);}
  if(!(visits%1000000))cerr<<"progress "<<visits<<" normal "<<normal<<" proof "<<defined<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
  U from=out.position();
  out.put(1);
  int base[64]={};U mates[64]={};U set=g.options(base,mates);
  Order B[64];int nb=order(set,base,B);
  assert(nb>0);
  for(int j=0;j<nb;j++){
    int ib=B[j].i;U b=cell(ib),m=mates[ib];
    Graph c;
    int wb[64];memcpy(wb,base,64*sizeof(int));
    if(!m)for(int i=0;i<g.n;i++)if(g.a[i]&b){
      int d=conf.hit[pc(g.a[i])];
      for(U t=g.a[i]^b;t;t&=t-1)wb[id(t)]+=d;
    }
    Order W[64];int nw=order(m?m:(g.used^b),wb,W);
    bool win=false;
    for(int i=0;i<nw;i++){
      U w=cell(W[i].i);c.move(g,b,w);
      U at=out.position();out.put(!i?0:W[i].i+1);
      if(solve(c,depth+1)){
         if(depth<mode)cerr<<"reply "<<ib<<" "<<W[i].i<<" prior "<<visits<<" defined "<<defined<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
         win=true;break;
      }
      if(!out.rollback(at))++tries;
    }
    if(!win){
      if(!out.rollback(from)){out.put(255);++aborted;}
      negative[q]=key.tag;return false;
    }
  }
  positive[q]=key.tag;
  ++defined;out.commit();return true;
 }
};

int main(int argc,char**argv){
  if(argc<4||argc>6){cerr<<"usage: encode goals.txt stream.raw bits [mode] [limit]"<<endl;return 2;}
  int sb=atoi(argv[3]);assert(sb>=10&&sb<=24);
  conf.choose(40,30,20,15,12,10,-1);
  ifstream input(argv[1]);int n;int k=0;
  FILE*f=fopen(argv[2],"wb");assert(f&&input.good());
  Engine bot(sb,f,argc>5?strtoull(argv[5],nullptr,10):U(1)<<47);
  if(argc>4)bot.mode=atoi(argv[4]);
  while(input>>n){
    Graph g;assert(n>=1&&n<=120);
    for(int i=0;i<n;i++){
      U v;input>>v;assert(!input.fail()&&pc(v)>=1&&pc(v)<=7);g.add(v);
    }
    g.canonical();bool ok=bot.solve(g);bot.out.commit();
    if(!ok){cerr<<"unresolved root "<<k+1<<endl;return 3;}
    fflush(f);
    cout<<"root "<<++k<<" verified candidates "<<bot.defined<<" visits "<<bot.visits<<" bytes "<<bot.out.written<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
  }
  assert(input.eof()&&k>0);
  int rc=fclose(f);assert(!rc);
  cout<<"DONE roots "<<k<<" defined "<<bot.defined<<" visits "<<bot.visits<<" hints "<<bot.tries<<" aborted "<<bot.aborted<<" bytes "<<bot.out.written<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
}

