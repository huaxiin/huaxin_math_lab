#include <map>
#include <set>
#include <string>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Key=uint64_t;
constexpr int K=0;
void check(bool b){if(!b)throw runtime_error("invalid certificate");}
int countBits(unsigned m){int t=0;for(;m;m&=m-1)++t;return t;}

// At a row boundary, the low 24 bits store four (distance, wait)
// pairs. The remaining 12 bits store two triples of diagonal codes.
// A code is 0 if hit by a white point, and otherwise 3 minus the
// number of endpoints already assigned to the diagonal.
struct Column{int state,loss,white,endpoint,pair;};
vector<Column> cols[64];
void columns(){
    for(int d=1;d<=7;d++){
        auto &c=cols[d];
        if(d<7)c.push_back({d+1,0,0,0,0});
        c.push_back({1,7-d,1,0,0});
        for(int j=1;j+d<=7;j++){
            c.push_back({1+8*j,6-d,0,1,1});
            cols[d+8*j].push_back({d+1+8*(j-1),0,0,int(j==1),0});
        }
    }
}
struct DStep{int profile,overlap;};
vector<DStep> diary[4096][256];
bool computed[4096][256];
const vector<DStep>& horizontal(int profile,int white,int vertical){
    const int tag=white*16+vertical;
    auto &out=diary[profile][tag];
    if(computed[profile][tag])return out;
    computed[profile][tag]=true;
    int overlap=max(0,countBits(white)-1);
    int code[2][4]{};
    for(int d=0;d<2;d++)for(int x=0;x<4;x++){
        int r=d?3-x:x;
        int a=r?((profile>>(6*d+2*(r-1)))&3):3;
        if(white&(1<<x)){
            // Use no diagonal pair if the line has a white cell.
            // Code 1 is also used for the fictitious older diagonals
            // when generating starting triples, so permit it here.
            if(a==2)return out;
            if(a==0)++overlap;
            a=0;
        }
        code[d][x]=a;
    }
    if(6*overlap>K)return out;
    // A nonvertical point can be saved for a black stone, used on
    // the horizontal line, or used on exactly one of the two diagonals.
    auto visit=[&](auto&&self,int x,int need,int next)->void{
        if(x==4){if(need==0)out.push_back({next,overlap});return;}
        int p=code[0][x],q=code[1][x];
        auto give=[&](int a,int b,int h){
            if((x==3&&a>1)||(x==0&&b>1))return;
            int z=next;
            if(x<3)z|=a<<(2*x);
            if(x>0)z|=b<<(6+2*(3-x));
            self(self,x+1,h,z);
        };
        if((white|vertical)&(1<<x)){give(p,q,need);return;}
        if(need>0)give(p,q,need-1);
        if(need>3-x)return;
        if(p>=2)give(p-1,q,need);
        if(q>=2)give(p,q-1,need);
        give(p,q,need);
    };
    visit(visit,0,white?0:2,0);
    sort(out.begin(),out.end(),[](DStep a,DStep b){return a.profile<b.profile;});
    out.erase(unique(out.begin(),out.end(),[](DStep a,DStep b){return a.profile==b.profile;}),out.end());
    return out;
}

template<class F> void advance(Key u,int remaining,F emit){
    auto generate=[&](auto&&self,int x,int cost,int w,int end,int pairs,Key z)->void{
        if(x==4){
            if((!w&&countBits(end)>2)||6*max(0,countBits(w)-1)+cost>remaining)return;
            for(auto a:horizontal(int(u>>24),w,end)){
                int c=cost+6*a.overlap;
                if(c<=remaining)emit(z|(Key(a.profile)<<24),c,pairs+a.overlap,w,pairs);
            }
            return;
        }
        for(auto s:cols[(u>>(6*x))&63]){
            if(cost+s.loss<=remaining)
                self(self,x+1,cost+s.loss,w+(s.white<<x),end+(s.endpoint<<x),pairs+s.pair,z|(Key(s.state)<<(6*x)));
        }
    };
    generate(generate,0,0,0,0,0,0);
}
vector<Key> initial(){
    // Three zero-loss rows, starting with no pending long vertical
    // pair. Pending upper endpoint of an adjacent pair is allowed.
    unordered_set<Key> a;
    for(int t=0;t<4096;t++){
        Key z=0;
        for(int i=0;i<6;i++)z|=Key(1)<<(24+2*i);
        for(int i=0;i<4;i++){
            int d=(t>>(3*i))&7;
            z|=Key(d?d:9)<<(6*i);
        }
        a.insert(z);
    }
    for(int i=0;i<3;i++){
        unordered_set<Key> b;
        for(Key u:a)advance(u,0,[&](Key v,int,int,int,int){b.insert(v);});
        a.swap(b);
    }
    return vector<Key>(a.begin(),a.end());
}


// A faithful finite test for all cyclic zero-loss white and vertical layouts.
// Only the edge labels are counted. Several valid horizontal/diagonal
// allocations may have the same label sequence.
using ArcList=vector<vector<int>>;
using Vertices=set<int>;
ArcList edges,backward;
vector<Key> keys;
vector<int> member;
vector<vector<int>> cyclic;
int phase(int i){
    Key x=keys.at(i);int v=0;
    for(int a=0;a<4;a++){
        int d=(x>>(6*a))&63;
        check(d==9||(1<=d&&d<=7));v|=(d==9?0:d)<<(3*a);
    }
    return v;
}
char mark(int u,int v){
    string s;
    for(int x=0;x<4;x++){
        if(((u>>(3*x))&7)==7)s+=char('0'+x);
        if(((v>>(3*x))&7)==0)s+=char('a'+x);
    }
    check(s.size()<=1);return s.empty()?'.':s[0];
}
string mirror(string s){
    for(char&c:s)if(c!='.')c=(c>='a'?'a'+'d':'0'+'3')-c;
    return s;
}
void make_graph(){
    columns();keys=initial();
    unordered_map<Key,int> names;
    for(int i=0;i<int(keys.size());i++)names.emplace(keys[i],i);
    for(int i=0;i<int(keys.size());i++){
        edges.emplace_back();
        advance(keys[i],0,[&](Key u,int cost,int,int,int){
            check(cost==0);
            auto [it,fresh]=names.emplace(u,int(keys.size()));
            if(fresh)keys.push_back(u);
            edges[i].push_back(it->second);
        });
    }
    int n=int(keys.size());
    backward.resize(n);size_t count=0;
    for(int i=0;i<n;i++)for(int j:edges[i]){
        backward[j].push_back(i);count++;
    }
    cout<<"Zero loss: "<<n<<" vertices, "<<count<<" arcs."<<endl;
    // Kosaraju, iterative. Keep each nontrivial SCC and each self-loop.
    vector<int> finish;
    vector<char> seen(n);
    for(int i=0;i<n;i++)if(!seen[i]){
        vector<pair<int,size_t>> stack={{i,0}};seen[i]=1;
        while(!stack.empty()){
            int j=stack.back().first;
            if(stack.back().second==edges[j].size()){
                finish.push_back(j);stack.pop_back();continue;
            }
            int q=edges[j][stack.back().second++];
            if(!seen[q]){seen[q]=1;stack.emplace_back(q,0);}
        }
    }
    member.assign(n,-1);fill(seen.begin(),seen.end(),0);
    reverse(finish.begin(),finish.end());
    for(int i:finish)if(!seen[i]){
        vector<int> g={i};seen[i]=1;
        for(size_t j=0;j<g.size();j++)for(int k:backward[g[j]])if(!seen[k]){
            g.push_back(k);seen[k]=1;
        }
        if(g.size()>1||find(edges[i].begin(),edges[i].end(),i)!=edges[i].end()){
            for(int v:g)member[v]=int(cyclic.size());
            cyclic.push_back(move(g));
        }
    }
}
const string A7=".13.02.",B7=".02.13.",AB="b.3.02.1d.",BA="a.2.13.0c.";
const string L34=AB+B7+BA+A7;
map<int,set<int>> projection(const vector<int>&g){
    map<int,set<int>> q;
    for(int i:g)for(int j:edges[i])if(member[j]==member[i])
        q[phase(i)].insert(phase(j));
    return q;
}
Vertices follow(Vertices start,const string& word){
    for(char c:word){
        Vertices next;
        for(int i:start)for(int j:edges[i])if(member[j]==member[i]
            &&mark(phase(i),phase(j))==c)next.insert(j);
        start=move(next);
    }
    return start;
}
set<string> shortOnly;
void simple(const vector<int>&g,const map<int,Vertices>&q){
    check(q.size()==7);
    int start=-1;
    for(auto&[p,a]:q){
        check(a.size()==1);
        if((p&7)==7){check(start<0);start=p;}
    }
    check(start>=0);
    string word;int p=start;Vertices vis;
    for(int t=0;t<7;t++){
        vis.insert(p);int v=*q.at(p).begin();
        word+=mark(p,v);p=v;
    }
    check(vis.size()==7&&p==start&&shortOnly.insert(word).second);
    bool yes=false;
    for(int i:g)if(phase(i)==start&&follow({i},word).count(i))yes=true;
    check(yes);
}
int seenLarge=0;
void large(const vector<int>& g,const map<int,Vertices>&q){
    bool flip=q.count(3306);
    auto sym=[&](string s){return flip?mirror(s):s;};
    const int a=flip?1941:2739,b=flip?3306:1374;
    check(!(seenLarge&(1<<flip)));seenLarge|=1<<flip;
    check(q.size()==32);
    for(auto&[k,row]:q)check(row.size()==size_t((k==a||k==b)?2:1));
    // All phase arcs lie on one of the following four first-return paths.
    Vertices vis;
    map<pair<int,int>,string> trans;
    for(int port:{a,b})for(int v:q.at(port)){
        int from=port;
        string word;
        for(;;){
            vis.insert(from);
            word+=mark(from,v);check(word.size()<=10);
            if(v==a||v==b)break;
            from=v;v=*q.at(v).begin();
        }
        check(trans.emplace(make_pair(port,v),word).second);
    }
    check(vis.size()==32);
    check(trans.at({a,a})==sym(A7)&&trans.at({a,b})==sym(AB));
    check(trans.at({b,b})==sym(B7)&&trans.at({b,a})==sym(BA));
    // The full states retain the diagonal information that the phases forget.
    Vertices va,vb;
    for(int i:g)if(phase(i)==a)va.insert(i);else if(phase(i)==b)vb.insert(i);
    check(follow(va,sym(AB+BA)).empty());
    check(follow(vb,sym(BA+AB)).empty());
    check(follow(vb,sym(B7+B7)).empty());
    // The short and long words close at the SAME state; every concatenation works.
    bool shared=false;
    for(int i:va)if(follow({i},sym(A7)).count(i)&&follow({i},sym(L34)).count(i)){
        if(!shared)cout<<"A="<<a<<" common diagonal code "<<(keys[i]>>24)
            <<" S="<<sym(A7)<<" L="<<sym(L34)<<endl;
        shared=true;
    }
    check(shared);
    string s=sym(A7);s+=s;
    check(shortOnly.insert(s.substr(s.find('0'),7)).second);
}
int main(){
    make_graph();check(cyclic.size()==10);
    for(auto &g:cyclic){
        auto q=projection(g);
        if(q.size()==7)simple(g,q);else large(g,q);
    }
    check(seenLarge==3&&shortOnly.size()==10&&L34.size()==34);
    cout<<"Pure 7-row cycles:";
    for(auto s:shortOnly)cout<<" "<<s;
    cout<<endl<<"PASS: eight simple and two mixed components."<<endl;
}

