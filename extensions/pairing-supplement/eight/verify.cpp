// Standalone C++17 verifier. The proof uses no transposition fingerprints,
// no time limit, no assumed move ordering, and no external solver.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using U=uint32_t;
using Key=uint64_t;
static void require(bool b){if(!b)throw runtime_error("failed check");}
static U bit(int j){require(0<=j&&j<32);return U(1)<<j;}
static U one(U t){return t&-t;}
static int sizeOf(U t){return __builtin_popcount(t);}
static int id(U a){return __builtin_ctz(a);}
static Key address(U b,U w){return Key(b)+ (Key(w)<<32);}
vector<U> real,shorts,columns;
static void init(){
 for(int d=-1;d<=1;d++)for(int y=0;y<8;y++){
  U g=0;
  for(int x=0;x<4;x++)g|=bit(x+4*((y+d*x+8)%8));
  shorts.push_back(g);real.push_back(g);
 }
 for(int x=0;x<4;x++){
  U a=0;
  for(int r=0;r<8;r++){
   U v=0;
   for(int j=0;j<7;j++)v|=bit(x+4*((j+r)%8));
   a|=v;real.push_back(v);
  }
  columns.push_back(a);
 }
 require(real.size()==56&&set<U>(real.begin(),real.end()).size()==56);
 for(U a:shorts)for(U b:real)require(a==b||sizeOf(a&b)<=1);
 // Check every opening can be translated and reflected into the two checked ones.
 for(int i=0;i<32;i++){
  auto transform=[&](int j){return bit((i%4<2?j%4:3-j%4)+4*((j/4+8-i/4)%8));};
  U all=0;
  for(int j=0;j<32;j++)all|=transform(j);
  require(all==~U(0)&&transform(i)==bit(min(i%4,3-i%4)));
  for(U e:real){
   U g=0;for(U v=e;v;v&=v-1)g|=transform(id(v));
   require(find(real.begin(),real.end(),g)!=real.end());
  }
 }
}
struct Need{
 U edges[32];
 int n=0;
 bool lost=false;
 Need(U b,U w){
  for(U g:shorts)if(!(w&g)){
   U m=g&~b;
   if(sizeOf(m)<=1){lost=true;return;}
   edges[n++]=m;
  }
  for(U a:columns){
   int count=sizeOf(w&a);
   if(count>=2)continue;
   U av=a&~(w|b);
   if(sizeOf(av)<2*(2-count)){lost=true;return;}
   edges[n++]=av;if(!count)edges[n++]=av;
  }
 }
 // Each of the n edges has two requests. Build an injection by BFS.
 // Reconstruct and verify actual pairs for all 56 targets on success.
 bool match(U b,U w)const{
  if(lost||2*n>sizeOf(~(b|w)))return false;
  int owner[32],assignment[32];fill_n(owner,32,-1);
  for(int root=0;root<2*n;root++){
   int parent[32],q[32],s=0,end=1,goal=-1;
   U used=0;q[0]=root;
   while(s<end&&goal<0){
    int left=q[s++];
    for(U options=edges[left/2]&~used;options;options&=options-1){
     int cell=id(options);used|=one(options);parent[cell]=left;
     if(owner[cell]<0){goal=cell;break;}
     q[end++]=owner[cell];
    }
   }
   if(goal<0)return false;
   while(true){
    int z=parent[goal];
    owner[goal]=z;
    if(z==root){assignment[z]=goal;break;}
    swap(assignment[z],goal);
   }
  }
  U mates[32]={},reserved=b|w;
  for(int j=0;j<2*n;j+=2){
   int u=assignment[j],v=assignment[j+1];
   U p=bit(u)|bit(v);
   require(u!=v&&!(p&reserved)&&(p&edges[j/2])==p);
   reserved|=p;mates[u]=bit(v);mates[v]=bit(u);
  }
  for(U g:real)if(!(g&w)){
   bool protectedLine=false;
   for(U t=g;t;t&=t-1)if(g&mates[id(t)]){protectedLine=true;break;}
   require(protectedLine);
  }
  return true;
 }
 // This ordering is a compressed representation of a response, not a pruning rule.
 U default_move(U x,U available)const{
  int score[32]={};
  for(int j=0;j<n;j++){
   U g=edges[j];
   if(sizeOf(g)==2&&(g&x))return g^x;
   int d=28+(1<<(8-sizeOf(g&~x)));
   for(U t=g&available;t;t&=t-1)score[id(t)]+=d;
  }
  U result=one(available);
  for(U t=available;t;t&=t-1)if(score[id(t)]>score[id(result)])result=one(t);
  return result;
 }
};
unordered_map<Key,U> attacks;
using Plays=vector<pair<U,U>>;
unordered_map<Key,Plays> replies;
unordered_set<Key> reached;
static void load_strategy(){
 ifstream lower("attacks7.txt"),upper("exceptions8.txt");
 require(lower.good()&&upper.good());
 U b,w;int x,y;string line;
 while(getline(lower,line)){
  istringstream f(line);
  require(bool(f>>b>>w>>x)&&!(b&w));
  require(attacks.emplace(address(b,w),bit(x)).second);
  f>>ws;require(f.eof());
 }
 while(getline(upper,line)){
  istringstream f(line);
  require(bool(f>>b>>w)&&!(b&w));
  Plays moves;U acted=0;
  while(f>>x){
   require(!(bit(x)&acted)&&bool(f>>y));
   moves.emplace_back(bit(x),bit(y));acted|=bit(x);
  }
  require(f.eof()&&!moves.empty());
  require(replies.emplace(address(b,w),moves).second);
 }
}
struct Stats{
 Key states=0,branches=0,leaves[9]={},touched=0,overrides=0,forced=0,slack=0,exhausted=0;
};
Stats lo,hi;
void black(U b,U w){
 require(!(b&w)&&sizeOf(b)==sizeOf(w));
 int t=sizeOf(w);
 Need a(b,w);
 if(a.lost){lo.forced++;return;}
 // At most four units vanish on any white move.
 if(a.n>16-t+3*(7-t)){lo.slack++;return;}
 if(t==7){require(!a.match(b,w));lo.exhausted++;return;}
 auto k=address(b,w);
 if(!reached.insert(k).second)return;
 require(!a.match(b,w));
 lo.states++;
 U x=attacks.at(k);
 U free=~(b|w);
 require(x&free);
 for(U g:real)if((g&(b|x))==g)return;
 for(U v=free^x;v;v&=v-1){lo.branches++;black(b|x,w|one(v));}
}

void white(U b,U w){
 require(!(b&w)&&sizeOf(b)==sizeOf(w));
 int t=sizeOf(w);require(t<=7);
 Need a(b,w);
 require(!a.lost);
 if(t>=6&&a.match(b,w)){hi.leaves[t]++;return;}
 auto k=address(b,w);
 if(!reached.insert(k).second)return;
 hi.states++;
 auto it=replies.find(k);
 if(it!=replies.end())hi.touched++;
 U free=~(b|w);
 for(U r=t?free:U(3);r;r&=r-1){
  U x=one(r);hi.branches++;
  for(U g:real)require((g&(b|x))!=g);
  U av=free^x;
  if(t==7){
   U found=0;
   for(U c=av;c;c&=c-1){
    U y=one(c);
    if(Need(b|x,w|y).match(b|x,w|y)){found=y;break;}
   }
   require(found!=0);hi.leaves[8]++;
  }else{
   U y=a.default_move(x,av);
   if(it!=replies.end())for(auto entry:it->second)if(x==entry.first){hi.overrides++;y=entry.second;}
   require(y&av);
   white(b|x,w|y);
  }
 }
}
int main(){
 init();load_strategy();
 black(0,0);
 require(attacks.size()==lo.states);
 cout<<"Lower: "<<lo.states<<" states; "<<lo.branches<<" replies. Threat "<<lo.forced<<", capacity "<<lo.slack<<", last check "<<lo.exhausted<<endl;
 reached.clear();
 white(0,0);
 require(replies.size()==hi.touched);
 size_t nex=0;for(auto &p:replies)nex+=p.second.size();
 require(nex==hi.overrides);
 cout<<"Upper: "<<hi.states<<" states; "<<hi.branches<<" attacks. Exceptions "<<hi.touched<<" states, "<<hi.overrides<<" moves."<<endl;
 for(int t=6;t<=8;t++)cout<<"White successes after "<<t<<" rounds: "<<hi.leaves[t]<<endl;
 cout<<"PASS d_per(8) = 8."<<endl;
}

