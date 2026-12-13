// Boundary loss and free slots on the first three rows. Read from
// the opposite end. The search closes over all heights n >= 7.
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
constexpr int INF=11;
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

struct State {
    int profile;
    array<uint8_t,4> col; // z + 8*r, distance and pending endpoint counter
    int cost;
    bool operator==(const State& r)const {
        return profile==r.profile && col==r.col && cost==r.cost;
    }
};
struct Hash {
    size_t operator()(const State& s) const {
        uint64_t z=s.profile;
        for(auto x:s.col) z=z*64+x;
        z=z*12+s.cost;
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
    auto visit=[&](auto&& self,int x,int b,int w,int v)->void {
        if(b>=INF) return;
        if(x>=4) {
            int a=new_losses(profiles[s.profile][0],w,y);
            if(b+6*a>=INF) return;
            int next=append(s.profile,w,v,y>=3);
            if(next) emit(State{next,dest,b+6*a});
            return;
        }
        int z=s.col[x]%8, r=s.col[x]/8;
        if(r) {
            if(z==7) return;
            dest[x]=uint8_t(z+1+8*(r-1));
            self(self,x+1,b,w,v|((r==1)<<x));
            return;
        }
        if(z<7) {
            dest[x]=uint8_t(z+1);
            self(self,x+1,b,w,v);
        }
        dest[x]=1;
        self(self,x+1,b+7-z,w|(1<<x),v);
        for(int k=1;k<=7-z;++k) {
            dest[x]=uint8_t(1+8*k);
            self(self,x+1,b+6-z,w,v|(1<<x));
        }
    };
    visit(visit,0,s.cost,0,0);
}

int main() {
    check(intern({})==0);
    check(intern({0,0})==1);
    Set active;
    active.insert({1,{1,1,1,1},0});
    Set past;
    array<int,25> best;
    best.fill(INF);
    // A downward scan finishes at the lower boundary. When the final
    // 3 rows are read bottom-up, each of the six truncated diagonals
    // is one of the masks below. Repeated hits already count in cost.
    vector<int> masks;
    for(int d=0;d<2;d++)for(int j=1;j<=3;j++){
        int m=0;
        for(int y=0;y<4-j;y++)m|=1<<(4*y+(d?3-j-y:j+y));
        masks.push_back(m);
    }
    for(int y=0;!active.empty();y++){
        Set next;
        for(auto s:active){
            successors(s,y,[&](State r){if(y<6||past.insert(r).second)next.insert(r);});
            if(y<7)continue;
            int b=s.cost;
            for(int i:s.col){
                if(i>=8){b=INF;break;}
                b+=7-i;
            }
            if(b>=INF)continue;
            
            auto flip=[](int v){return (v>>8)+(v&240)+((v&15)<<8);};
            auto &p=profiles.at(s.profile);
            for(size_t j=1;j<p.size();j++){
                int hits=0;
                for(auto mask:masks)if(mask&flip(p[0]))hits++;
                int z=weight(p[j])+2*hits;
                check(z>=0&&z<int(best.size()));
                for(int i=0;i<=z;i++)best[i]=min(best[i],b);
            }
        }
        active.swap(next);
    }
    cout<<"Closure for n>=7: "<<past.size()<<" states. Capped minima:";
    for(int i=0;i<int(best.size());i++){
        cout<<" "<<best[i];
        check(best[i]>=(i<=1?6:i<=3?7:i<=5?10:11));
    }
    cout<<endl<<"PASS: boundary profile lemma."<<endl;
}

