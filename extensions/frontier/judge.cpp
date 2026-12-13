// A second, standalone decision procedure for the short frontiers.
// Compile with g++ -std=c++17 -O3 -march=native judge.cpp -o judge
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Set = std::vector<U>;
constexpr int D = 64;
inline int sizeOf(U x) {return __builtin_popcountll(x);}
inline int indexOf(U x) {return __builtin_ctzll(x);}
inline U first(U x) {return x & (-x);}
inline U place(int i) {return U(1)<<i;}
inline bool sub(U a,U b) {return (a&b)==a;}
inline U scramble(U x) {
    x ^= x>>28; x *= 0x165667919e3779f9ULL;
    x ^= x>>33; x *= 0x9e3779b97f4a7c15ULL;
    return x^(x>>26);
}
struct Position {
    Set e;
    U used = 0;
    // State just before a black move. Return -1 for a black win, +1 for
    // a white defence and 0 for a position still requiring search.
    int shorten() {
        for (;;) {
            std::sort(e.begin(),e.end());
            int n=0;
            U seen=0,many=0,bonds=0;
            for (U m:e) {
                if (sizeOf(m)<2) return -1;
                bool larger=false;
                for (int j=0;j<n;j++) if (sub(e[j],m)) {larger=true;break;}
                if (larger) continue;
                e[n++]=m;
                if (sizeOf(m)==2) {
                    if (m&bonds) return -1;
                    bonds|=m;
                }
                many|=m&seen;seen|=m;
            }
            e.resize(n);
            if (e.empty()) return 1;
            used=seen;
            if (seen==many) return 0;
            U freeOfOthers=seen^many, deduct=0;
            int kept=0;
            for (U m:e) {
                if (sizeOf(m&freeOfOthers)>=2) continue;
                if ((m&freeOfOthers) && sizeOf(m)==2) {
                    deduct|=m&many;
                    continue;
                }
                e[kept++]=m;
            }
            if (kept==n) return 0;
            e.resize(kept);
            for (U& m:e) m &= ~deduct;
        }
    }
    Position step(U b,U w) const {
        Position r;
        r.e.reserve(e.size());
        for (U m:e) if (!(m&w)) r.e.push_back(m&~b);
        return r;
    }
    // Two representatives per target are sufficient. Failure to find
    // them is not used for pruning.
    bool pairs() const {
        if (2*e.size()>unsigned(sizeOf(used))) return false;
        U at[D]={};
        auto seek = [&](auto&& self,U m,U& reached)->bool {
            while (m&~reached) {
               U y=first(m&~reached);int i=indexOf(y);reached|=y;
               if (!at[i] || self(self,at[i],reached)) {at[i]=m;return true;}
            }
            return false;
        };
        for (U m:e) for (int j=0;j<2;j++) {
            U reached=0;
            if (!seek(seek,m,reached)) return false;
        }
        return true;
    }
    // One relabeling, not a test for isomorphism by signatures.
    // The cache always compares the full sorted residual family.
    U key(Set& s, int rounds) const {
        int n=0,idx[D]; U c[D]={},d[D]={};
        for (U t=used;t;t-=first(t)) idx[n++]=indexOf(t);
        for (int j=0;j<rounds;j++) {
            for (int k=0;k<n;k++) d[idx[k]]=0;
            for (U m:e) {
               U a=13*sizeOf(m);
               if (j) for (U t=m;t;t-=first(t)) a^=c[indexOf(t)];
               U code=scramble(a+41);
               for (U t=m;t;t-=first(t)) d[indexOf(t)]+=code;
            }
            for (int k=0;k<n;k++) c[idx[k]]=scramble(d[idx[k]]);
        }
        std::sort(idx,idx+n,[&](int a,int b){return c[a]<c[b]||(c[a]==c[b]&&a<b);});
        for (int k=0;k<n;k++) d[idx[k]]=place(k);
        s.reserve(e.size());
        U h=0;
        for (U m:e) {
            U a=0;
            for (U t=m;t;t-=first(t)) a|=d[indexOf(t)];
            s.push_back(a); h+=scramble(a);
        }
        std::sort(s.begin(),s.end());
        return h;
    }
};
struct Choice {
    U bit; int value;
    bool operator<(const Choice& q) const {
        return value>q.value || (value==q.value&&bit<q.bit);
    }
};
struct Entry {Set data; int outcome=0;};
struct Solver {
    std::vector<Entry> cache;
    U nodes=0,hits=0,total=0;
    int rounds;
    Solver(int bits,int r):cache(U(1)<<bits),rounds(r) {}
    int play(Position p) {
        total++;
        int out=p.shorten();
        if (out) return out;
        Set key;
        U slot=p.key(key,rounds)&(cache.size()-1);
        Entry& ent=cache[slot];
        if (ent.data==key) {hits++;return ent.outcome;}
        nodes++;
        int result=search(p);
        ent.data.swap(key);
        ent.outcome=result;
        return result;
    }
    int search(const Position& p) {
        if (p.pairs()) return 1;
        constexpr int wt[]={0,0,32,22,16,11,8,6};
        int base[D]={}; U same[D],forced[D]={};
        std::fill(same,same+D,p.used);
        for (U m:p.e) {
            int r=sizeOf(m);
            if (r<2 || r>7) throw std::runtime_error("bad edge");
            for (U t=m;t;t-=first(t)) {
                int i=indexOf(t);
                base[i]+=wt[r];same[i]&=m;
                if (r==2) forced[i]=m^first(t);
            }
        }
        Choice attack[D],reply[D];int nc=0;
        for (U t=p.used;t;t-=first(t)) {
            U x=first(t);int i=indexOf(x);
            // Every goal containing x also contains each point of same[i].
            // Prefer a point with strictly larger incidence, or the least
            // numbered representative of an equal incidence class.
            bool dominated=false;
            for (U q=same[i]^x;q;q-=first(q))
                if (first(q)<x || !(same[indexOf(q)]&x)) {dominated=true;break;}
            if (!dominated) attack[nc++]={x,base[i]};
        }
        if (!nc) throw std::runtime_error("no maximal attack");
        std::sort(attack,attack+nc);
        for (int h=0;h<nc;h++) {
            U b=attack[h].bit;int i=indexOf(b);
            if (forced[i]) {
                if (play(p.step(b,forced[i]))<0) return -1;
                continue;
            }
            int v[D]; std::copy(base,base+D,v);
            for (U m:p.e) if (m&b) {
                int r=sizeOf(m);
                for (U t=m^b;t;t-=first(t)) v[indexOf(t)]+=wt[r-1]-wt[r];
            }
            int k=0;
            for (U t=p.used^b;t;t-=first(t)) reply[k++]={first(t),v[indexOf(t)]};
            std::sort(reply,reply+k);
            bool found=false;
            for (int j=0;j<k;j++) if (play(p.step(b,reply[j].bit))>0) {
                found=true;break;
            }
            if (!found) return -1;
        }
        return 1;
    }
};
int main(int argc,char** argv) {
    std::ios::sync_with_stdio(false);
    int bits=argc>1?std::atoi(argv[1]):18;
    int rounds=argc>2?std::atoi(argv[2]):2;
    if (bits<8 || bits>22 || rounds<0 || rounds>6) return 2;
    Solver s(bits,rounds);
    std::string name;int n;
    while (std::cin>>name>>n) {
        if (n<0 || n>500) return 3;
        Position p;
        for (int j=0;j<n;j++) {
            U m;
            if (!(std::cin>>m) || sizeOf(m)>7) return 4;
            p.e.push_back(m);
        }
        auto before=s.nodes;
        int result=s.play(p);
        std::cout<<name<<" "<<result<<" "<<(s.nodes-before)<<" "<<s.nodes<<" "<<s.total<<" "
                 <<double(clock())/CLOCKS_PER_SEC<<std::endl;
    }
}

