// A finite-state lower-bound check for all h >= 19. C++17, no libraries.
// Compile using e.g. g++ -std=c++17 -O2 check_lower.cpp -o check_lower
// There is no search horizon after the first 19 rows. Termination is by
// saturation of a finite graph. The cost cutoff 11 is the theorem's threshold.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Bits=uint16_t;
using Profile=vector<Bits>;
constexpr int INF=12;
constexpr int FULL=15;

void check(bool p) { if(!p) throw runtime_error("failed invariant"); }
int weight(int m) { int n=0; for(;m;m&=m-1) ++n; return n; }
struct ProfileHash {
    size_t operator()(const Profile& p) const {
        size_t h=0;
        for(int x:p) h=h*1000003u+x;
        return h;
    }
};

// A profile stores the white history in p[0], then an antichain of
// possible sets of unassigned cells in the last three rows. Among sets
// with identical history a superset can do everything a subset can do.
vector<Profile> profiles;
unordered_map<Profile,int,ProfileHash> names;
unordered_map<uint64_t,int> memo;
int intern(const Profile& p) {
    auto at=names.emplace(p,int(profiles.size()));
    if(at.second) profiles.push_back(p);
    return at.first->second;
}
int append(int id,int w,int v,bool full) {
    uint64_t k=uint64_t(id)*512+full*256+w*16+v;
    auto pos=memo.find(k);
    if(pos!=memo.end()) return pos->second;
    const auto& old=profiles[id];
    int W=old.front()|(w<<12);
    vector<Bits> avail;
    for(size_t j=1;j<old.size();++j)
        avail.push_back(old[j]|((FULL^(w|v))<<12));
    for(int line:{0xf000,0x8421,0x1248}) {
        if((line!=0xf000&&!full)||(W&line)) continue;
        vector<Bits> next;
        for(int m:avail) {
            // Enumerate every two-point subset of unused points on line.
            int d=m&line;
            for(int p=d;p;p=(p-1)&d) if(weight(p)==2)
                next.push_back(m^p);
        }
        avail.swap(next);
        if(avail.empty()) return memo[k]=0;
    }
    for(auto& m:avail) m>>=4;
    sort(avail.rbegin(),avail.rend());
    avail.erase(unique(avail.begin(),avail.end()),avail.end());
    Profile result{Bits(W>>4)};
    for(int m:avail) {
        bool dominated=false;
        for(size_t j=1;j<result.size();++j)
            if((result[j]&m)==m) { dominated=true; break; }
        if(!dominated) result.push_back(Bits(m));
    }
    int ans=intern(result);
    memo.emplace(k,ans);
    return ans;
}

// Extra hits of transverse lines with previous white hits, plus hits
// of diagonals whose beginning lies below row 0.
int new_losses(int history,int w,int y) {
    int a=max(0,weight(w)-1);
    for(int x=0;x<4;++x) if(w&(1<<x)) {
        for(int d:{1,-1}) {
            int from=d==1 ? x : 3-x;
            if(y<from) { ++a; continue; }
            for(int j=1;j<=from;++j)
                if(history&(1<<(4*(3-j)+x-j*d))) { ++a; break; }
        }
    }
    return a;
}
// The first white hit of each diagonal cut off at the top has not
// yet been charged. Its possible last row is h, h+1 or h+2.
int top_losses(int history) {
    int a=0;
    for(int j=0;j<3;++j)
        for(int line:{0x8421,0x1248}) a+=bool(history&(line<<(4*j)));
    return a;
}

// If u=P+A, remember u exactly below 5, otherwise remember u modulo 4.
// This map commutes with addition of every nonnegative increment.
int cls(int u) { return u<5 ? u : 5+(u-5)%4; }
struct State {
    int profile;
    array<uint8_t,4> col; // z + 8*r, distance and pending endpoint counter
    int u,cost;
    bool operator==(const State& r)const {
        return profile==r.profile && col==r.col && u==r.u && cost==r.cost;
    }
};
struct Hash {
    size_t operator()(const State& s) const {
        uint64_t z=s.profile;
        for(auto x:s.col) z=z*64+x;
        z=(z*9+s.u)*12+s.cost;
        z^=z>>30; z*=0xbf58476d1ce4e5b9ULL;
        z^=z>>27; z*=0x94d049bb133111ebULL;
        return z^(z>>31);
    }
};
using Set=unordered_set<State,Hash>;

// At the start of row y, z=y-(previous marker's lower endpoint).
// r=1 reserves the present cell as a pair's upper endpoint.
// Credit 7 for a white marker, 6 for a vertical pair, then subtract z.
// The lower and upper endpoints of a vertical pair are distinct.
template<class Emit>
void successors(State s,int y,Emit emit) {
    array<uint8_t,4> dest{};
    auto visit=[&](auto&& self,int x,int b,int u,int w,int v)->void {
        if(b>=INF) return;
        if(x==4) {
            int a=new_losses(profiles[s.profile][0],w,y);
            if(b+6*a>=INF) return;
            int next=append(s.profile,w,v,y>=3);
            if(next) emit(State{next,dest,cls(u+a),b+6*a});
            return;
        }
        int z=s.col[x]%8, r=s.col[x]/8;
        if(r) {
            if(z==7) return;
            dest[x]=uint8_t(z+1+8*(r-1));
            self(self,x+1,b,u,w,v|((r==1)<<x));
            return;
        }
        if(z<7) {
            dest[x]=uint8_t(z+1);
            self(self,x+1,b,u,w,v);
        }
        dest[x]=1;
        self(self,x+1,b+7-z,u,w|(1<<x),v);
        for(int k=1;k<=7-z;++k) {
            dest[x]=uint8_t(1+8*k);
            self(self,x+1,b+6-z,u+1,w,v|(1<<x));
        }
    };
    visit(visit,0,s.cost,s.u,0,0);
}

int main() {
    check(intern({})==0);
    check(intern({0,0})==1);
    Set active;
    active.insert({1,{1,1,1,1},0,0});
    for(int y=0;y<19;y++) {
        Set next;
        for(auto s:active) successors(s,y,[&](State r){next.insert(r);});
        active.swap(next);
    }
    cout<<"After 19 rows: "<<active.size()<<" states."<<endl;
    deque<State> q(active.begin(),active.end());
    array<int,9> least;
    least.fill(INF);
    while(!q.empty()) {
        State s=q.front(); q.pop_front();
        // Close the four columns with fictitious white markers at h.
        int b=s.cost;
        for(int i:s.col) {
            if(i>=8) { b=INF; break; }
            b+=7-i;
        }
        int a=top_losses(profiles[s.profile][0]);
        int j=cls(s.u+a);
        least[j]=min(least[j],b+6*a);
        // Every y>=3 has exactly the same rule. A repeated state
        // goes back to an already explored or already queued vertex.
        successors(s,19,[&](State r){
            if(active.insert(r).second) q.push_back(r);
        });
    }
    cout<<"Reachable states at all heights >=19: "<<active.size()<<endl;
    cout<<"Capped minima for classes 0..8:";
    for(int x:least) cout<<" "<<x;
    cout<<endl;
    check(least==array<int,9>{12,11,10,9,8,11,10,12,12});
    cout<<"PASS. 12 means no accepting cost below 12."<<endl;
}
