#include <array>
#include <cstdio>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <cstdint>
using Mask=unsigned;
using std::vector;
int n;Mask all;vector<Mask> targets;
std::unordered_map<uint32_t,bool> table;
bool black_turn(Mask black,Mask white){
  uint32_t key=(black<<16)|white;
  auto it=table.find(key);if(it!=table.end())return it->second;
  vector<Mask> live;
  for(Mask g:targets)if(!(g&white))live.push_back(g);
  if(live.empty())return true;
  Mask open=all&~(black|white);
  if(!open)return false;
  for(Mask u=open;u;u&=u-1){
    Mask b=u&-u, possible=open^b;
    for(Mask g:live)if(!(g&~(black|b))){table[key]=false;return false;}
    bool defended=false;
    for(Mask w=possible;w;w&=w-1)if(black_turn(black|b,white|(w&-w))){defended=true;break;}
    if(!defended){table[key]=false;return false;}
  }
  return table[key]=true;
}
int main(){
 unsigned b,w;int k;
 while(std::scanf("%d %u %u %d",&n,&b,&w,&k)==4){
  all=(1u<<n)-1;targets.resize(k);for(Mask& g:targets)std::scanf("%u",&g);
  table.clear();bool result=black_turn(b,w);
  std::printf("%d %zu\n",int(result),table.size());std::fflush(stdout);
 }
}
