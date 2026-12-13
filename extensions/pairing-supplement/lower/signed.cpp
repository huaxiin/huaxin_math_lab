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
constexpr int INF=10000000;
void check(bool yes){if(!yes)throw runtime_error("certificate rejected");}
int cnt(int m){int n=0;while(m){m&=m-1;n++;}return n;}
using P=array<int,6>;
using Potential=array<int,81>;
struct Board{
 int black=0,white=0;
 Board play(int bit,bool w)const{
  check(!(bit&(black|white)));
  return w?Board{black,white|bit}:Board{black|bit,white};
 }
 int row(int y)const{
  int h=0;
  for(int x=3;x>=0;x--){
   int b=1<<(4*y+x);
   h=h*3+((white&b)?2:(black&b)?1:0);
  }
  return h;
 }
 // Literal masks for each diagonal fragment in the three old rows.
 // Entries are -1 (white) or a bit-set of its blank ranks.
 P profile(int offset)const{
  P p{};
  for(int s=0;s<2;s++)for(int a=1;a<=3;a++){
   int e=0;
   for(int i=0;i<a;i++){
    int j=4*(offset+3-a+i)+(s?3-i:i);
    if((white>>j)&1){e=-1;break;}
    if(!((black>>j)&1))e|=1<<i;
   }
   p[3*s+a-1]=e;
  }
  return p;
 }
};
P compress(P p){
 for(int& x:p)if(x>=0)x=cnt(x&3)+(x&4);
 return p;
}
map<P,Potential> table;
vector<Board> fourth;
int indexof[81];
struct Option{int w,b;bool past;};
struct Job{
 vector<Option> moves;
 bool playable=true;
 int after=-1,cost=0,pressure=0;
 bool possible=true;
};
map<pair<P,int>,int> memo;
vector<Job> jobs;
map<P,int> lineid;
int add_line(P p){
 if(!table.count(p))return -1;
 auto it=lineid.emplace(p,int(lineid.size()));return it.first->second;
}
int build(Board g){
 constexpr int horizontal=15<<12;
 constexpr int diag[2]={(1<<0)|(1<<5)|(1<<10)|(1<<15),
                        (1<<3)|(1<<6)|(1<<9)|(1<<12)};
 auto k=make_pair(g.profile(0),g.row(3));
 auto f=memo.find(k);if(f!=memo.end())return f->second;
 int blocked=g.black|g.white;
 int active=0;
 bool mayShift=g.white&horizontal;
 if(!mayShift)active|=horizontal;
 for(int d:diag)if(!(d&g.white)){
  active|=d;
  if(cnt(d&g.black)>2)mayShift=false;
 }
 if((g.black&horizontal)==horizontal)return -1;
 for(int d:diag)if((g.black&d)==d)return -1;
 Job j;
 // Count the black points above the cut and the demands of the six
 // crossing diagonals, conservatively treating every old blank as usable.
 j.pressure=cnt(g.black&horizontal);
 for(int mask:g.profile(0))if(mask>=0)j.pressure+=max(0,2-cnt(mask));
 // Two live two-point lines cannot require the same free point.
 int used=0;
 for(int e:{horizontal,diag[0],diag[1]})if(!(e&g.white)){
  int f=e&~g.black;
  if(cnt(f)<2)j.possible=false;
  if(cnt(f)==2){if(f&used)j.possible=false;used|=f;}
 }
 if(mayShift){
  j.after=add_line(compress(g.profile(1)));
  j.cost=10-22*cnt(g.white&horizontal);
 }
 active&=~blocked;
 for(int m=active;m;m&=m-1){
  int x=m&-m;
  int u=build(g.play(x,true));
  int v=build(g.play(x,false));
  check(u>=0);
  j.moves.push_back({u,v,x<(1<<12)});
  if(v<0)j.playable=false;
 }
 int idx=int(jobs.size());jobs.push_back(j);
 memo[k]=idx;return idx;
}
struct Next{
 vector<pair<int,int>> moves;
 bool playable=true;
};
vector<Next> choices;
void nextrows(){
 fill(indexof,indexof+81,-1);
 for(int h=80;h>=0;h--){
  Board q;
  for(int t=h,x=0;x<4;x++,t/=3){
   if(t%3)q=q.play(1<<x,t%3==2);
  }
  if(cnt(q.white)>1||q.black==15)continue;
  check(h==q.row(0));indexof[h]=int(fourth.size());fourth.push_back(q);
  Next n;
  if(!q.white)for(int m=15&~q.black;m;m&=m-1){
   int x=m&-m;
   int u=indexof[q.play(x,true).row(0)];
   int v=indexof[q.play(x,false).row(0)];
   check(u>=0);
   if(v<0)n.playable=false;
   n.moves.emplace_back(u,v);
  }
  choices.push_back(n);
 }
 check(choices.size()==47);
}
void read(const char*path){
 ifstream f(path);int a,b,c,n;check(bool(f>>a>>b>>c>>n));
 check(a==12&&b==12&&c==22&&n>0&&n<=10000);
 for(int i=0;i<n;i++){
  P p;for(auto& x:p)check(bool(f>>x));
  check(!table.count(p));
  auto& row=table[p];row.fill(-50000);
  for(int j=0;j<47;j++){
   int h,v;check(bool(f>>h>>v));
   check(0<=h&&h<=80&&indexof[h]>=0&&row[h]==-50000&&-1000<=v&&v<=10000);
   row[h]=v;
  }
 }
}
int main(int argc,char**argv){
 nextrows();read(argc>1?argv[1]:"scan.txt");
 // All possible histories of the three old rows, including padding.
 map<P,Board> reps;
 for(int t=0;t<531441;t++){
  Board q;
  for(int i=0,a=t;i<12;i++,a/=3)if(a%3)q=q.play(1<<i,a%3==2);
  P p=q.profile(0);
  if(table.count(compress(p)))reps.emplace(p,q);
 }
 vector<pair<int,int>> queries;
 for(auto& [p,q]:reps)for(auto r:fourth){
  Board g{q.black|(r.black<<12),q.white|(r.white<<12)};
  int z=build(g);
  if(z>=0)queries.emplace_back(z,table.at(compress(p))[r.row(0)]);
 }
 cout<<"profiles "<<table.size()<<" literal profiles "<<reps.size()<<" local nodes "<<jobs.size()<<endl;
 int n=int(choices.size());
 vector<int> at(jobs.size()*n),pot(lineid.size()*n);
 for(auto&[p,id]:lineid)for(int i=0;i<n;i++)pot[n*id+i]=table.at(p)[fourth[i].row(0)];
 for(int j=0;j<(int)jobs.size();j++){
  auto& r=jobs[j];
  for(int i=0;i<n;i++){
   int s=(r.after<0)?INF:pot[r.after*n+i]+r.cost;
   int w=-INF,b=INF;
   for(auto op:r.moves){
    w=max(w,at[op.w*n+i]-(op.past?22:0));
    if(op.b>=0)b=min(b,at[op.b*n+i]+12);
   }
   for(auto [u,v]:choices[i].moves){
    w=max(w,at[j*n+u]);
    if(v>=0)b=min(b,at[j*n+v]+12);
   }
   if(!r.playable||!choices[i].playable)b=-INF;
   if(r.possible&&choices[i].playable){
    int z=r.pressure+cnt(fourth[i].black);
    int g=z<=1?6:z<=3?7:z<=5?10:11;
    b=max(b,-3*z-g);
   }
   at[j*n+i]=min(s,max(w,b));
  }
 }
 for(auto [j,v]:queries)check(at[n*j+indexof[0]]<=v);
 P first;first.fill(-1);
 int p0=table.at(first)[0];check(p0<=49);
 cout<<"PASS  inequalities "<<queries.size()<<" decision states "<<at.size()<<" initial "<<p0<<" bound h-"<<(60+p0)/10<<endl;
}



