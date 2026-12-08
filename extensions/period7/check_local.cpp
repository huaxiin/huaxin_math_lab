// Independent checker for a local defensive strategy. Input: height, ordinary
// goal masks, then the proof file. White moves in cells outside the retained
// area can instead be used to advance a virtual copy of the local game.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask=std::uint64_t;
using Family=std::vector<Mask>;
using Steps=std::vector<std::pair<int,int>>;
void require(bool valid,const char* message){if(!valid)throw std::runtime_error(message);}
int count(Mask v){return __builtin_popcountll(v);}
int point(Mask v){return __builtin_ctzll(v);}
Family reduce(Family raw){
 std::sort(raw.begin(),raw.end(),[](Mask a, Mask b){return count(a)<count(b)||(count(a)==count(b)&&a<b);});
 Family minimal;
 for(Mask e:raw){bool covered=false;for(Mask f:minimal)if((e&f)==f){covered=true;break;}if(!covered)minimal.push_back(e);}
 for(;;){std::array<int,64> occ{};for(Mask e:minimal) for(;e;e&=e-1)++occ[point(e)];
   Family retained;for(Mask e:minimal){int n=0;for(Mask p=e;p;p&=p-1)n+=occ[point(p)]==1;
     if(n<2)retained.push_back(e);}
   if(retained.size()==minimal.size())return minimal;
   minimal.swap(retained);
 }
}
bool terminal(const Family& f){
 std::vector<Mask> copies;for(Mask e:f){copies.push_back(e);copies.push_back(e);}
 std::array<int,64> owner;owner.fill(-1);
 auto assign=[&](auto&& self,int task,Mask& used)->bool{
   for(Mask a=copies[task];a;a&=a-1){Mask p=a&-a;if(used&p)continue;used|=p;
     int j=point(p);if(owner[j]<0||self(self,owner[j],used)){owner[j]=task;return true;}}
   return false;};
 for(int t=0;t<int(copies.size());++t){Mask used=0;if(!assign(assign,t,used))return false;}return true;
}
struct Checker{
 std::vector<Steps> nodes{Steps()};
 std::vector<bool> visited{false};
 std::vector<Family> known{Family()};
 long long responses=0,checked=0;
 void read(const char* name){
   std::ifstream in(name);require(bool(in),"missing certificate");std::string line;
   while(std::getline(in,line)){std::istringstream row(line);int id;row>>id;
     require(id==int(nodes.size()),"nonconsecutive proof node");std::string entry;Steps s;
     while(row>>entry){auto k=entry.find(':');require(k!=std::string::npos,"malformed step");
       s.emplace_back(std::stoi(entry.substr(0,k)),std::stoi(entry.substr(k+1)));}
     nodes.push_back(s);known.emplace_back();visited.push_back(false);}
 }
 void visit(int i,const Family& goals){
   if(!i){require(terminal(goals),"invalid leaf pairing");return;}
   if(visited[i]){require(known[i]==goals,"invalid transposition");return;}
   visited[i]=true;known[i]=goals;++checked;
   Mask cells=0;for(Mask e:goals){require(count(e)>=2,"black winning threat");cells|=e;}
   require(count(cells)==int(nodes[i].size()),"incomplete black branching");int j=0;
   for(Mask p=cells;p;p&=p-1){Mask black=p&-p;auto [white,child]=nodes[i][j++];
     require(white>=0&&white<64&&((cells^black)&(Mask(1)<<white)),"illegal White response");
     require(child>=0&&child<i,"cyclic node");Family next;
     for(Mask e:goals)if(!(e&(Mask(1)<<white)))next.push_back(e&~black);
     visit(child,reduce(next));++responses;}
 }
};
int main(int argc,char** argv){
 if(argc!=2)return 2;Family raw;Mask e;while(std::cin>>e)raw.push_back(e);
 require(!raw.empty(),"empty goal table");Checker check;check.read(argv[1]);int root=int(check.nodes.size())-1;
 check.visit(root,reduce(raw));require(check.checked==root,"unvisited node");
 std::cout<<raw.size()<<" local goals; "<<root<<" proof nodes; "<<check.responses<<" branches verified.\n";
}
