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

 int compress(){
    int k=0;used=twice=both=0;
    for(int i=0;i<n;i++){
      U e=a[i];
      if(!(e&(e-1)))return BLACK;
      bool drop=false;
      for(int j=0;j<k;){
        U v=a[j]&e;
        if(v==a[j]){drop=true;break;}
        if(v==e){a[j]=a[--k];continue;}
        ++j;
      }
      if(!drop)a[k++]=e;
    }
    n=k;
    for(int i=0;i<n;i++){
        U e=a[i];twice|=used&e;used|=e;
        if(pc(e)==2){if(e&both)return BLACK;both|=e;}
    }
    return n?UNKNOWN:WHITE;
 }
 int exactSimple(){
   if(2*n>pc(used))return 0;
   U at[64]={},allocated=0;
   auto add=[&](auto&& self,U e,U&marked)->bool{
     U f=e&~allocated;
     if(f){allocated|=low(f);at[id(f)]=e;return true;}
     for(U m=e&~marked;m;m=e&~marked){
       int i=id(m);marked|=cell(i);
       if(self(self,at[i],marked)){at[i]=e;return true;}
     }
     return false;
   };
   for(int i=0;i<n;i++)for(int t=0;t<2;t++){
      U marked=0;
      if(!add(add,a[i],marked))return 0;
   }
   return n;
 }
 // Prune a disjoint pair of standard adjacent forced endpoints only
 // when no other goal touches it.
 void isolated(int& pairs,bool onlyForced){
   int k=0;
   for(int i=0;i<n;i++){
     U e=a[i];if(!(e&twice)&&(!onlyForced||pc(e)==2)){pairs++;used^=e;continue;}
     a[k++]=e;
   }
   n=k;
 }

 struct Witness {U pair[32];int n=0;};
 // This routine supplies an explicit table, not only a yes/no test.
 // Nonvertical goals intersect in at most one cell. A vertical pair can
 // be shared by several live intervals in the same column.
 bool together(Witness& result,int bound)const{
   int top=min(bound,pc(used)/2);
   if(top<=0)return false;
   U E[96],column[4][16];
   int k=0,d[4]={},nonempty=0;
   for(int j=0;j<n;j++){
     U v=a[j];int col=id(v)&3;
     if(!(v&~(U(0x1111111111111111ULL)<<col))){
       if(!d[col]++)nonempty++;
       if(d[col]>16)return false;
       column[col][d[col]-1]=v;
     }else E[k++]=v;
   }
   if(k+nonempty>top||k+nonempty==n)return false;
   for(int c=0;c<4;c++)sort(column[c],column[c]+d[c]);
   auto check=[&](int len){
      int at[64];U occupied=0;
      auto extend=[&](auto&& self,int j,U& seen)->bool{
        U m=E[j]&~occupied;
        if(m){at[id(m)]=j;occupied|=low(m);return true;}
        for(U t=E[j]&~seen;t;t=E[j]&~seen){
          int i=id(t);seen|=cell(i);
          if(self(self,at[i],seen)){at[i]=j;return true;}
        }
        return false;
      };
      for(int j=0;j<len;j++)for(int h=0;h<2;h++){
        U seen=0;if(!extend(extend,j,seen))return false;
      }
      if(pc(occupied)!=2*len)return false;
      result.n=len;
      fill_n(result.pair,len,0);
      for(U u=occupied;u;u&=u-1)result.pair[at[id(u)]]|=low(u);
      return true;
   };
   auto build=[&](auto&& self,int c,int i,int l)->bool{
      if(l>top)return false;
      if(c==4)return check(l);
      if(i==d[c])return self(self,c+1,0,l);
      if(l==top)return false;
      U common=column[c][i];
      int b=i+1;
      for(;b<d[c]&&pc(common&column[c][b])>=2;b++)common&=column[c][b];
      for(int j=b;j>i;j--){
        U q=column[c][i];
        for(int k=i+1;k<j;k++)q&=column[c][k];
        E[l]=q;
        if(self(self,c,j,l+1))return true;
      }
      return false;
   };
   return build(build,0,0,k);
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

constexpr int MAXN=96;
struct Key {
  U hash=0,literalHash=0;
  uint32_t v[MAXN];
  int n=0;
};
using Count=int;
constexpr Count BAD=-2, LIMIT=-1;
constexpr Count pack(int k,int q){return (k<<8)|q;}
constexpr int delay(Count t){return t>>8;}
constexpr int fillTime(Count t){return t&255;}
Count extend(Count t,int r){
  if(t<0)return t;
  return pack(delay(t)?delay(t)+r:0,fillTime(t)+r);
}
// Ranks of sets of size <=7 drawn from at most 64 cell indices.
// Offsets sort by size. Within a size use combinadic rank, low indices first.
uint32_t chooseN[65][9],baseRank[9];
void initRanks(){
   for(int i=0;i<=64;i++){
      chooseN[i][0]=1;
      for(int j=1;j<=7;j++){
         chooseN[i][j]=i==0?0:chooseN[i-1][j]+chooseN[i-1][j-1];
      }
   }
   for(int j=1;j<=8;j++)baseRank[j]=baseRank[j-1]+chooseN[64][j-1];
}
template<int W>struct Rows{
 struct Row{U digest=0;uint32_t mask[W];};
 vector<Row> tab;
 U mask;
 void allocate(int bits){tab.resize(U(1)<<bits);mask=tab.size()-1;}
 Count get(const Key& k)const{
    U idx=k.hash&mask;
    const Row& e=tab[idx];
    if(((e.digest^k.hash)>>16)||!uint16_t(e.digest))return LIMIT;
    if(memcmp(k.v,e.mask,k.n*4)!=0)return LIMIT;
    return int(uint16_t(e.digest))-3;
 }
 void save(const Key&k,Count res){
    Row&e=tab[k.hash&mask];
    e.digest=(k.hash&~U(65535))|(res+3);
    memcpy(e.mask,k.v,k.n*4);
 }
};
struct Store{
 Rows<12> a;Rows<24>b;Rows<MAXN>c;
 Store(int bits){a.allocate(bits-1);b.allocate(bits-2);c.allocate(bits-5);}
 Count get(const Key&k)const{return k.n<=12?a.get(k):k.n<=24?b.get(k):c.get(k);}
 int save(const Key&k,Count t){
   if(t==LIMIT)return t;
   if(k.n<=12)a.save(k,t);else if(k.n<=24)b.save(k,t);else c.save(k,t);
   return t;
 }
};
struct Engine{
 Store cache;
 int mode=1,iso=3;
 U visits=0,normal=0,hits=0,budget=0,nodes[2][MAXN+1]{};
 Engine(int bits):cache(bits){}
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
  assert(q<=64&&g.n<=MAXN);
  k.n=g.n;
  U h=0;
  for(int j=0;j<g.n;j++){
    U y=0;for(U t=g.a[j];t;t&=t-1)y|=c[id(t)];
    int pos=0;uint32_t r=0;
    for(U t=y;t;t&=t-1)r+=chooseN[id(t)][++pos];
    assert(pos>=2&&pos<=7);
    r+=baseRank[pos];k.v[j]=r;
    h+=mix64(r);
    k.literalHash+=mix64(y);
  }
  sort(k.v,k.v+g.n);
  k.hash=(h&((U(1)<<57)-1))|(U(g.n)<<57);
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

 bool light=false,group=false,onlyForced=false;
 struct Good {int value=BAD;vector<uint32_t> key;};
 vector<Good> checked;
 FILE* stream=nullptr;
 U countChecked=0,countLinks=0,countChoices=0;
 Count prove(Graph&g,int kl,int ql,int depth=0){
  int pairs=0;
  int term=light?g.compress():g.kernel(pairs);
  if(light)g.isolated(pairs,onlyForced);
  assert(term!=BLACK&&pairs<=ql);
  if(term==WHITE||!g.n)return pack(0,pairs);
  int V=pc(g.used);
  ql=min(ql-pairs,V/2);
  kl=min({max(0,kl-pairs),ql,onlyForced?ql:max(0,(V-3)/2)});
  if(light&&ql>=g.n&&g.exactSimple()){
    fputc(3,stream);return pack(0,pairs+g.n);
  }
  Graph::Witness witness;
  auto writeTable=[&](){
    fputc(witness.n,stream);
    for(int j=0;j<witness.n;j++){
       U p=witness.pair[j];assert(pc(p)==2);
       fputc(id(p),stream);fputc(id(p&(p-1)),stream);
    }
  };
  if(group&&g.together(witness,ql)){
    fputc(4,stream);writeTable();return pack(0,pairs+witness.n);
  }
  bool tableNow=!kl&&light&&!g.exactSimple();
  if(tableNow){bool yes=group&&g.together(witness,32);assert(yes);}
  assert(ql>=1);
  Key key;canon(g,key);
  auto&rec=checked[key.literalHash&(checked.size()-1)];
  if(rec.value>=0&&delay(rec.value)<=kl&&fillTime(rec.value)<=ql&&
       rec.key.size()==size_t(key.n)&&!memcmp(rec.key.data(),key.v,key.n*4)){
    fputc(0,stream);countLinks++;
    return extend(rec.value,pairs);
  }
  fputc(tableNow?5:kl?1:2,stream);
  if(tableNow)writeTable();
  int base[64]={};U mates[64]={};
  U set=g.options(base,mates);assert(set);
  countChecked++;
  int worstK=0,worstQ=0;
  for(U s=set;s;s&=s-1){
    int ib=id(s);U b=cell(ib),m=mates[ib];
    int wb[64];memcpy(wb,base,sizeof(wb));
    if(!m)for(int i=0;i<g.n;i++)if(g.a[i]&b){
      int d=conf.hit[pc(g.a[i])];
      for(U v=g.a[i]^b;v;v&=v-1)wb[id(v)]+=d;
    }
    Order W[64];int nw=order(m?m:(g.used^b),wb,W);
    bool win=false;
    for(int i=0;i<nw;i++){
       U w=cell(W[i].i);
       Graph c;c.move(g,b,w);
       int t=solve(c,depth+1,max(0,kl-1),ql-1);
       if(t==BAD)continue;
       assert(t>=0);
       if(!m){fputc(!i?0:W[i].i+1,stream);countChoices++;}
       c.move(g,b,w);
       t=prove(c,max(0,kl-1),ql-1,depth+1);
       if(kl)worstK=max(worstK,1+delay(t));worstQ=max(worstQ,1+fillTime(t));
       win=true;
       if(depth==0)cerr<<"black "<<ib<<" white "<<W[i].i<<" nodes "<<countChecked<<" upper "<<worstK<<" "<<worstQ<<endl;
       break;
    }
    assert(win);
  }
  assert(worstK<=kl&&worstQ<=ql);
  rec.value=pack(worstK,worstQ);
  rec.key.assign(key.v,key.v+key.n);
  return extend(rec.value,pairs);
 }
 Count solve(Graph&g,int depth=0,int kl=32,int ql=32){
  ++normal;
  int pairs=0;
  int term=light?g.compress():g.kernel(pairs);
  if(light)g.isolated(pairs,onlyForced);
  if(pairs>ql||term==BLACK)return BAD;
  if(term==WHITE||!g.n)return pack(0,pairs);
  int V=pc(g.used);
  ql=min(ql-pairs,V/2);
  kl=min({max(0,kl-pairs),ql,onlyForced?ql:max(0,(V-3)/2)});
  if(ql<1)return BAD;
  int simple=(light&&(kl==0||ql>=g.n))?g.exactSimple():0;
  if(simple&&ql>=simple)return pack(0,simple+pairs);
  Graph::Witness wit;
  if(group&&g.together(wit,ql))return pack(0,wit.n+pairs);
  if(!kl&&!simple&&!(group&&g.together(wit,32)))return BAD;
  Key key;
  canon(g,key);
  U ctx=(U(kl)<<6)+ql;
  // keep the exact node length and both time budgets.
  key.hash=(key.hash&(~U(0)<<57))|(ctx<<45)|((key.hash^mix64(ctx))&((U(1)<<45)-1));
  auto r=cache.get(key);
  if(r!=LIMIT){hits++;return extend(r,pairs);}
  if(visits>=budget)return LIMIT;
  ++visits;
  if(mode&&!(visits%500000))cerr<<"progress "<<visits<<" residuals "<<normal<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
  int base[64];U mates[64];U set=g.options(base,mates);
  Order B[64];
  int nb=order(set,base,B);
  assert(nb>0);
  int worstK=0,worstQ=0;
  for(int j=0;j<nb;j++){
    int ib=B[j].i;U b=cell(ib),m=mates[ib];
    if(depth<mode)cerr<<"at "<<visits<<" depth "<<depth<<" "<<j<<"/"<<nb<<" b"<<ib<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
    Graph c;
    int wb[64];
    memcpy(wb,base,64*sizeof(int));
    if(!m)for(int i=0;i<g.n;i++)if(g.a[i]&b){
      int d=conf.hit[pc(g.a[i])];
      for(U t=g.a[i]^b;t;t&=t-1)wb[id(t)]+=d;
    }
    Order W[64];int nw=order(m?m:(g.used^b),wb,W);
    bool win=false;
    for(int i=0;i<nw;i++){
     U w=cell(W[i].i);c.move(g,b,w);
     int v=solve(c,depth+1,max(0,kl-1),ql-1);
     if(depth<mode)cerr<<"reply "<<W[i].i<<" result "<<v<<" at "<<visits<<endl;
     if(v==LIMIT)return LIMIT;
     if(v==BAD)continue;
     if(kl)worstK=max(worstK,1+delay(v));worstQ=max(worstQ,1+fillTime(v));
     win=true;break;
    }
    if(!win){nodes[0][g.n]++;return cache.save(key,BAD);}
  }
  ++nodes[1][g.n];
  assert(worstK<=kl&&worstQ<=ql&&worstK<=worstQ&&2*worstQ<=pc(g.used));
  cache.save(key,pack(worstK,worstQ));
  return extend(pack(worstK,worstQ),pairs);
 }
};

Graph endblock(int n){
 Graph g;
 for(int i=0;i<n;i++)g.add(U(15)<<(4*i));
 for(int i=0;i<n-3;i++){g.add(U(0x8421)<<(4*i));g.add(U(0x1248)<<(4*i));}
 for(int i=0;i<n-6;i++)for(int x=0;x<4;x++)g.add(U(0x1111111)<<(4*i+x));
 for(int x=0;x<4;x++)g.add(U(0x1111)<<x);
 g.add(cell(2)|cell(5)|cell(8));g.add(cell(1)|cell(6)|cell(11));g.add(cell(1)|cell(4));
 g.canonical();return g;
}



#ifndef COUNTERPLAY
int main(int argc,char**argv){
 if(argc!=7&&argc!=8){cerr<<"usage: generate height K Q search_bits proof_bits advice_file [light|group|exact]"<<endl;return 2;}
 int h=atoi(argv[1]),kl=atoi(argv[2]),ql=atoi(argv[3]);
 int sb=atoi(argv[4]),pb=atoi(argv[5]);
 assert(4<=h&&h<=16&&0<kl&&kl<=ql&&ql<=2*h&&sb>6&&sb<=24&&pb>=10&&pb<=23);
 initRanks();
 conf.choose(40,30,20,15,12,10,-1);
 Engine bot(sb);bot.mode=1;bot.light=argc==8;bot.onlyForced=argc==8&&string(argv[7])=="exact";bot.group=bot.onlyForced||(argc==8&&string(argv[7])=="group");bot.budget=1ull<<48;
 auto g=endblock(h);
 auto t=bot.solve(g,0,kl,ql);
 cerr<<"found "<<t<<" states "<<bot.visits<<" t "<<double(clock())/CLOCKS_PER_SEC<<endl;
 if(t<0)return 1;
 bot.checked.resize(U(1)<<pb);
 bot.stream=fopen(argv[6],"wb");assert(bot.stream);
 fputc(pb+32*bot.light+32*bot.onlyForced,bot.stream);
 g=endblock(h);
 t=bot.prove(g,kl,ql);
 int e=fclose(bot.stream);assert(!e);
 cout<<"C"<<h<<" k="<<delay(t)<<" q="<<fillTime(t)<<" defined="<<bot.countChecked
     <<" references="<<bot.countLinks<<" advice="<<bot.countChoices
     <<" t="<<double(clock())/CLOCKS_PER_SEC<<endl;
}

#endif

