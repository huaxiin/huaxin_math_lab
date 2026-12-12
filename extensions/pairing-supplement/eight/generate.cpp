// Prototype exact pairing deadline on 4 x 8 cylinder. No search cutoff except chosen node budget.
// Two copies per surviving H or D, two per unit of remaining V demand 2-min(w,2).
#include <bits/stdc++.h>
using namespace std;
using M=uint32_t;
using I=uint64_t;
constexpr M ALL=~M(0);
inline M low(M a){return a&-a;}
inline int pc(M a){return __builtin_popcount(a);}
inline int ix(M a){return __builtin_ctz(a);}
M line[24],col[4];
M point(int x,int y){return M(1)<<(4*(y&7)+x);}
void init(){
 int n=0;
 for(int y=0;y<8;y++)for(int d:{0,1,-1}){M a=0;for(int x=0;x<4;x++)a|=point(x,y+d*x);line[n++]=a;}
 for(int x=0;x<4;x++)col[x]=M(0x11111111)<<x;
}
struct Graph{
 int n=0;M e[32];bool fail=false;
 void load(M b,M w){
  n=0;fail=false;
  for(M a:line)if(!(a&w)){
   M d=a&~b;if(pc(d)<2){fail=true;return;}
   e[n++]=d;
  }
  for(M a:col){
   int need=2-pc(a&w);if(need<=0)continue;
   M d=a&~(b|w);if(pc(d)<need*2){fail=true;return;}
   for(int j=0;j<need;j++)e[n++]=d;
  }
 }
 // All cells that may be left unused in some matching.
 M slack(M free,bool first=false)const{
  M used=0,who[32],seen;
  auto aug=[&](auto&&self,M g)->bool{
   M t=g&~used;
   if(t){M z=low(t);used|=z;who[ix(z)]=g;return true;}
   for(M r=g&~seen;r;r=g&~seen){
    M x=low(r);seen|=x;
    if(self(self,who[ix(x)])){who[ix(x)]=g;return true;}
   }
   return false;
  };
  for(int i=0;i<n;i++)for(int j=0;j<2;j++){
   seen=0;
   if(!aug(aug,e[i]))return 0;
  }
  if(first)return 1;
  M outside=free^used;
  bool progress=true;
  while(progress){
   progress=false;
   for(M t=used;t;t&=t-1)if(who[ix(t)]&outside){used^=low(t);outside|=low(t);progress=true;}
  }
  return outside;
 }
};
int K;
struct Entry {I key;int v;};
vector<Entry> tab;
I visited[17],effort[17],hits[17],limit=20000000,total=0;
I indexhash(I a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return (a^(a>>31))&(tab.size()-1);}
struct Choice{int i,v;};
int moves(Choice*ls,M set,int *s){
 int n=0;
 for(M t=set;t;t&=t-1){int i=ix(t),j=n++;for(;j>0&&ls[j-1].v<s[i];j--)ls[j]=ls[j-1];ls[j]={i,s[i]};}
 return n;
}
struct Exhausted{};
struct Action{uint8_t data[32]{};};
unordered_map<I,Action> optimal;
unordered_map<I,uint8_t> forceBlack;
int strategy=0;
bool rootdetail=false;
int f(M b,M w){
 int t=pc(w);
 visited[t]++;
 Graph g;g.load(b,w);
 int lim=16+3*K-4*t;
 if(g.fail||g.n>lim)return 0;
 M free=~(b|w);
 if(g.n<=16-t&&g.slack(free,true))return 1;
 if(t>=K)return 0;
 I key=(I(w)<<32)+b;Entry &z=tab[indexhash(key)];
 if(z.key==key&&z.v){hits[t]++;return z.v>0;}
 if(total++>=limit)throw Exhausted{};
 effort[t]++;
 if(t+1==K){
  M ok=0;
  for(M r=free;r;r&=r-1){
   M y=low(r);Graph h;h.load(b,w|y);
   if(h.fail||h.n>16-K)continue;
   ok|=h.slack(free^y);
   if(ok==free){z={key,1};return 1;}
  }
  if(K==7)forceBlack[key]=ix(free^ok);
  z={key,-1};return 0;
 }
 int sb[32]={};M pair[32]={};int degree[32]={};
 for(int i=0;i<g.n;i++){
  M e=g.e[i];int k=pc(e);
  for(M r=e;r;r&=r-1){int q=ix(r);sb[q]+=1<<(8-k);degree[q]++;if(k==2)pair[q]|=e^low(r);}
 }
 if(strategy%2)for(int i=0;i<32;i++)sb[i]+=24*degree[i];
 Action a{}; Choice B[32],W[32];
 int nb=moves(B,t?free:3,sb);
 for(int j=0;j<nb;j++){
  int ib=B[j].i;M x=M(1)<<ib,forced=pair[ib];
  bool ok=false;M choice=0;
  if(pc(forced)<2){
   int sw[32]={};
   if(!forced){
    for(int i=0;i<g.n;i++){
     M e=g.e[i];int v=1<<(8-pc(e)+(bool)(e&x));
     for(M r=e&~x;r;r&=r-1)sw[ix(r)]+=v;
    }
    for(int i=0;i<32;i++)sw[i]+=((strategy/2)%2?64:28)*degree[i];
   }
   int nw=moves(W,forced?forced:free^x,sw);
   for(int k=0;k<nw;k++){
    M y=M(1)<<W[k].i;
    int rem=g.n;
    for(M e:line)if(!(e&w)&&(e&y))rem--;
    if(pc(w&col[W[k].i%4])<2)rem--;
    if(rem>lim-4)continue;
    if(f(b|x,w|y)){ok=true;choice=y;a.data[ib]=ix(y)+32*(k>0);break;}
   }
  }
  if(t==0||(rootdetail&&t==1))cout<<"root at "<<b<<" "<<w<<" attack "<<ib<<" response "<<(choice?ix(choice):-1)<<" cost "<<total<<endl;
  if(!ok){if(K==7)forceBlack[key]=ib;z={key,-1};return 0;}
 }
 if(K==8)optimal[key]=a;
 z={key,1};return 1;
}

vector<I> points;
unordered_set<I> reached;
long long cases=0,exceptions=0;
void collect(M b,M w){
 I k=(I(w)<<32)+b;
 if(!reached.insert(k).second)return;
 M empty=~(b|w);
 if(K==7){
  auto z=forceBlack.find(k);
  if(z==forceBlack.end())return;
  points.push_back(k);
  M x=M(1)<<z->second;
  if(pc(b)==6)return;
  for(M r=empty^x;r;r&=r-1)collect(b|x,w|low(r));
 }else{
  auto z=optimal.find(k);
  if(z==optimal.end())return;
  bool used=0;
  for(M r=b?empty:3;r;r&=r-1){
   int val=z->second.data[ix(r)];cases++;
   if(val>=32){exceptions++;used=true;}
   if(pc(b)<6)collect(b|low(r),w|(M(1)<<(val&31)));
  }
  if(used)points.push_back(k);
 }
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 init();tab.resize(1<<23);
 K=atoi(argv[1]);limit=200000000;strategy=0;
 if(K!=7&&K!=8)return 1;
 int v=f(0,0);
 if(v!=(K==8))throw logic_error("unexpected result");
 collect(0,0);
 sort(points.begin(),points.end());
 ofstream s(K==7?"attacks7.txt":"exceptions8.txt");
 for(auto k:points){
  M b=M(k),w=M(k>>32);
  s<<b<<" "<<w;
  if(K==7)s<<" "<<int(forceBlack.at(k));
  else for(M r=b?~(b|w):3;r;r&=r-1){
   int y=optimal.at(k).data[ix(r)];
   if(y>=32)s<<" "<<ix(r)<<" "<<y-32;
  }
  s<<"\n";
 }
 cout<<"bound "<<K<<" result "<<v<<" positions "<<points.size()<<" choices "<<cases<<" exceptions "<<exceptions<<endl;
}

