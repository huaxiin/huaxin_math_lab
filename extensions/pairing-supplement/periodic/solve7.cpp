#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using M=uint32_t;
constexpr M all=(M(1)<<28)-1;
int pop(M x){return __builtin_popcount(x);}
int index_of(M x){return __builtin_ctz(x);}
M point(int x,int y){return M(1)<<(4*((y+7)%7)+x);}
vector<M> lines;
void chk(bool ok){if(!ok)throw runtime_error("failed");}
bool perfect(const vector<M>& edges){
 M owns[28]={},used=0,seen=0;
 auto extend=[&](auto&&self,M q)->bool{
  M left=q&~used;
  if(left){M a=left&-left;used|=a;owns[index_of(a)]=q;return true;}
  for(M u=q&~seen;u;u=q&~seen){
   M b=u&-u;seen|=b;
   if(self(self,owns[index_of(b)])){owns[index_of(b)]=q;return true;}
  }
  return false;
 };
 for(M e:edges)for(int j=0;j<2;j++){
  seen=0;if(!extend(extend,e))return false;
 }
 return true;
}
vector<M> ordered(M cells,const vector<M>&edges){
 int sc[28]={};
 for(M e:edges)for(M u=e;u;u&=u-1)sc[index_of(u)]+=1<<(8-pop(e));
 vector<M> out;
 for(M u=cells;u;u&=u-1)out.push_back(u&-u);
 stable_sort(out.begin(),out.end(),[&](M p,M q){return sc[index_of(p)]>sc[index_of(q)];});
 return out;
}
using Key=pair<M,M>;
struct Proof{bool can;map<M,M>play;};
map<Key,Proof> cache;
bool force_white(M b,M w){
 auto key=make_pair(b,w);
 auto it=cache.find(key);if(it!=cache.end())return it->second.can;
 vector<M> live;
 for(M g:lines)if(!(w&g)){
  M v=g&~b;
  if(pop(v)<=1)return false;
  live.push_back(v);
 }
 M free=all^(b|w);
 if(live.size()*2<=size_t(pop(free))&&perfect(live))return true;
 if(pop(b)==5)return false;
 Proof p{false,{}};
 for(M move:ordered(free,live)){
  M must=0;vector<M> rest;
  for(auto g:live){
   M j=g&~move;
   if(pop(j)==1)must|=j;
   rest.push_back(j);
  }
  M chosen=0;
  if(pop(must)<=1)for(M reply:ordered(must?must:free^move,rest)){
    if(force_white(b|move,w|reply)){chosen=reply;break;}
  }
  if(!chosen){cache.emplace(key,Proof{false,{}});return false;}
  p.play[move]=chosen;
 }
 p.can=true;cache.emplace(key,p);return true;
}
set<Key> emitted;
ofstream upper("white5.txt");
void emit(M b,M w){
 auto key=make_pair(b,w);auto f=cache.find(key);
 if(f==cache.end()||!emitted.insert(key).second)return;
 chk(f->second.can);
 upper<<b<<" "<<w;for(auto [i,j]:f->second.play)upper<<" "<<index_of(j);upper<<"\n";
 for(auto [i,j]:f->second.play)emit(b|i,w|j);
}
map<Key,M> failure;
// Sufficient to prevent White hitting 15 distinct targets by move 4,
// or to get down to one empty point on some unblocked target.
bool delay(M b,M w){
 int need=15-4*(4-pop(w)),hit=0;vector<M>live;
 for(M e:lines)if(e&w)hit++;else{
  M u=e&~b;if(pop(u)<2)return true;live.push_back(u);
 }
 if(hit<need)return true;
 if(pop(b)==4)return false;
 Key key{b,w};auto f=failure.find(key);
 if(f!=failure.end())return bool(f->second);
 M free=all^(b|w);
 for(M x:ordered(b?free:1,live)){
  bool ok=true;
  for(M r=free^x;r;r&=r-1)if(!delay(b|x,w|(r&-r))){ok=false;break;}
  if(ok){failure[key]=x;return true;}
 }
 failure[key]=0;return false;
}
ofstream lower("black4.txt");set<Key> blackemitted;
void out(M b,M w){
 Key k{b,w};auto f=failure.find(k);
 if(f==failure.end()||!blackemitted.insert(k).second)return;
 M x=f->second;chk(x);lower<<b<<" "<<w<<" "<<index_of(x)<<"\n";
 for(M r=all^(b|w|x);r;r&=r-1)out(b|x,w|(r&-r));
}
int main(){
 for(int r=0;r<7;r++)for(int d:{-1,0,1}){
  M t=0;for(int x=0;x<4;x++)t|=point(x,r+d*x);lines.push_back(t);
 }
 for(int x=0;x<4;x++){M t=0;for(int r=0;r<7;r++)t|=point(x,r);lines.push_back(t);}
 for(int b:{0,1}){
  M i=point(b,0),j=point(3-b,0);
  chk(force_white(i,j));emit(i,j);
 }
 cout<<"white nodes "<<emitted.size()<<endl;
 chk(delay(0,0));out(0,0);cout<<"black nodes "<<blackemitted.size()<<endl;
}
