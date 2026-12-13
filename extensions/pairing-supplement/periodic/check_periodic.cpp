// Verify the two integer potentials for the periodic strip.
// C++17, standard library only. No heuristic cuts or search depths.
// The loss threshold 8 is part of the mathematical statement.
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
constexpr int K=8;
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
struct State{Key key;int start,distance;};
struct Arc{int to;uint8_t c,m;int8_t gain0,gain1;};
vector<State> states;
vector<Arc> arcs;
int n,seeds;
void graph(){
    auto s=initial();
    seeds=int(s.size());
    unordered_map<Key,int> names;
    vector<vector<int>> buckets(K+1);
    auto put=[&](Key u,int d){
        auto v=names.emplace(u,int(states.size()));
        if(v.second)states.push_back({u,0,K+1});
        int i=v.first->second;
        if(states[i].distance>d){states[i].distance=d;buckets[d].push_back(i);}
    };
    for(Key u:s)put(u,0);
    for(int t=0;t<=K;t++)for(size_t j=0;j<buckets[t].size();j++){
        int i=buckets[t][j];
        if(states[i].distance!=t)continue;
        int deg=0;
        advance(states[i].key,K-t,[&](Key u,int c,int,int,int){put(u,t+c);deg++;});
        states[i].start=deg;
    }
    n=int(states.size());
    int off=0;
    for(auto&v:states){int d=v.start;v.start=off;off+=d;}
    states.push_back({0,off,0});
    arcs.reserve(off);
    for(int i=0;i<n;i++){
        check(int(arcs.size())==states[i].start);
        advance(states[i].key,K-states[i].distance,[&](Key u,int cost,int m,int white,int pairs){
            // Each column marker starts with new distance 1. The
            // one-row contribution to Q + A is popcount(white)+m.
            int q=countBits(white)+m;
            int z0=(u&7)==1,z1=((u>>6)&7)==1;
            int markers=0;
            for(int x=0;x<4;x++)markers+=((u>>(6*x))&7)==1;
            check(markers==countBits(white)+pairs);
            arcs.push_back({names.at(u),uint8_t(cost),uint8_t(m),int8_t(q-4*z0),int8_t(q-4*z1)});
        });
    }
    check(int(arcs.size())==off);
    cout<<"initial "<<seeds<<" reachable "<<n<<" arcs "<<off<<endl;
}
void restrict_graph(){
    // Every relevant closed walk starts at an initial triple and
    // returns to it for total cost <= 8. Retain all such possibilities.
    vector<int> tail(n,K+1);
    fill_n(tail.begin(),seeds,0);
    bool change=true;
    while(change){
        change=false;
        for(int i=seeds;i<n;i++){
            if(!tail[i])continue;
            for(int j=states[i].start;j<states[i+1].start;j++){
                auto a=arcs[j];
                if(tail[i]>tail[a.to]+a.c){change=true;tail[i]=tail[a.to]+a.c;}
            }
        }
    }
    vector<int> index(n,-1);
    int sz=0;
    for(int i=0;i<n;i++)if(states[i].distance+tail[i]<=K)index[i]=sz++;
    int used=0;
    for(int i=0;i<n;i++)if(index[i]>=0){
        int start=states[i].start;
        states[index[i]].start=used;
        for(int j=start;j<states[i+1].start;j++){
            Arc a=arcs[j];
            if(states[i].distance+a.c+tail[a.to]>K)continue;
            a.to=index[a.to];check(a.to>=0);arcs[used++]=a;
        }
    }
    n=sz;states.resize(n+1);states[n].start=used;arcs.resize(used);
    cout<<"return paths: "<<n<<" vertices, "<<used<<" arcs"<<endl;
}
vector<int> positive;
void verify(int col,int mode){
    // Mode 0 proves 8 U_i <= 3 B. Mode 1 proves -4 U_i <= 3 B.
    // Mode 2 proves 17 B <= 8(P+A) on the tight arcs of mode 0.
    auto weight=[&](int i,Arc a){
        int u=col?a.gain1:a.gain0;
        int w=8*u-3*a.c;
        if(mode==0)return w;
        if(mode==1)return -4*u-3*a.c;
        if(positive[a.to]!=positive[i]+w)return -100000000;
        return 17*a.c-8*a.m;
    };
    vector<int> v(n,0),active(n);
    for(int i=0;i<n;i++)active[i]=i;
    vector<char> queued(n,0);
    while(!active.empty()){
        vector<int> more;
        for(int i:active)for(int j=states[i].start;j<states[i+1].start;j++){
            auto a=arcs[j];
            int p=v[i]+weight(i,a);
            if(v[a.to]>=p)continue;
            check(p<100000);
            v[a.to]=p;
            if(!queued[a.to]){queued[a.to]=1;more.push_back(a.to);}
        }
        active.swap(more);
        for(int i:active)queued[i]=0;
    }
    int examined=0;
    for(int i=0;i<n;i++)for(int j=states[i].start;j<states[i+1].start;j++){
        auto a=arcs[j];
        int w=weight(i,a);
        if(w==-100000000)continue;
        check(v[a.to]>=v[i]+w);
        examined++;
    }
    cout<<"column "<<col<<" test "<<mode<<" max "<<*max_element(v.begin(),v.end())<<" checked "<<examined<<endl;
    if(!mode)positive.swap(v);
}
int main(){
    columns();graph();restrict_graph();
    for(int col=0;col<2;col++)for(int k=0;k<3;k++)verify(col,k);
    cout<<"PASS: all potential inequalities."<<endl;
}
