// White upper bounds on one seam, including the two-region switching rule.
// C++17, no external input. Use --all-black to try each supported black cell.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Family = std::uint32_t;
using Weights = std::array<int,48>;
constexpr Mask one(int i) { return Mask{1}<<i; }
constexpr Mask cell(int x,int y) { return one(x+4*(y+6)); }
int index(Mask v) { return __builtin_ctzll(v); }
int count(Mask v) { return __builtin_popcountll(v); }
Mask first(Mask v) { return v&-v; }
Mask take(Mask& v, const Weights& weights) {
    Mask p=first(v);
    for (Mask t=v-p; t; t&=t-1)
        if (weights[index(t)]>weights[index(p)]) p=first(t);
    v^=p;
    return p;
}
void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}
std::array<Mask,30> lines{};
std::array<Family,48> incident{};
constexpr Family original=(Family{1}<<30)-1;
bool allBlack=false;
void initialize(bool clipped=false) {
    incident.fill(0);

    int j=0;
    for (int r=-3;r<0;++r) for (int slope:{-1,1}) {
        Mask e=0;
        for (int x=0;x<4;++x) e|=cell(x,r+(slope>0?x:3-x));
        lines.at(j++)=e;
    }
    for (int x=0;x<4;++x) for (int r=-6;r<0;++r) {
        Mask e=0;
        for (int i=0;i<7;++i)
            if (!clipped || (-3<=r+i && r+i<=2)) e|=cell(x,r+i);
        lines.at(j++)=e;
    }
    require(j==30,"geometry");
    for (int i=0;i<j;++i) for (Mask e=lines[i];e;e&=e-1)
        incident[index(e)]|=Family{1}<<i;
}
// Store literal keys. An address collision can cause only recomputation.
struct Entry { Mask b; Family g; unsigned short tag, result; };
constexpr unsigned bits=22;
std::vector<Entry> ordinary(one(bits)), joint(one(bits-2));
Mask calls=0, nodes=0, flexible=0;
Entry& address(std::vector<Entry>& table, Mask b, Family g,unsigned k){
    Mask z=(b*0x4bbf1fe3d05217edULL)^(g*0x913c83bcb3bda9a3ULL)^(k*0x3befeb65a2695601ULL);
    return table[(z^(z>>34))&(table.size()-1)];
}
// A cell i whose incidence set is contained in j's can be replaced
// by j. For equal sets keep just the least index.
Mask maximal(Mask active, Family g) {
    Mask out=0;
    for (Mask t=active;t;t&=t-1) {
        Family a=incident[index(t)]&g;
        Mask candidates=active;
        for (Family f=a;f;f&=f-1) candidates&=lines[index(f)];
        if (first(candidates)!=first(t)) continue;
        bool keep=true;
        for (candidates&=candidates-1;candidates;candidates&=candidates-1)
            if ((incident[index(candidates)]&g)!=a) {keep=false;break;}
        if (keep) out|=first(t);
    }
    return out;
}
// W or B to move according to white. k counts remaining white moves.
// g encodes targets not yet hit by White. b contains all still relevant
// black stones. Any target with no free point has already been won by Black.
bool can(Mask b, Family g, int k, bool white){
    ++calls;
    if (!g) return true;
    if (k<=0) return false;
    Mask live=0, unit=0;
    for (Family a=g;a;a&=a-1) {
        Mask e=lines[index(a)], f=e&~b;
        if (!f) return false;
        if (!(f&(f-1))) {
            if (!white) return false;
            unit|=f;
            if (unit&(unit-1)) return false;
        }
        live|=e;
    }
    if (unit) return can(b,g&~incident[index(unit)],k-1,false);
    b&=live;
    Mask free=live&~b;
    unsigned tag=2*k+white;
    auto& rec=address(ordinary,b,g,tag);
    if (rec.g==g && rec.b==b && rec.tag==tag) return rec.result;
    ++nodes;
    auto save=[&](bool ok){
        rec={b,g,static_cast<unsigned short>(tag),static_cast<unsigned short>(ok)};
        return ok;
    };
    Family omit=0;
    Mask used=0;
    int disjoint=0;
    for (Family a=g;a;a&=a-1) {
        int i=index(a);
        Mask f=lines[i]&~b;
        if (!(used&f)) { used|=f; ++disjoint; }
        Family supersets=g;
        for (Mask v=f;v && supersets!=(Family{1}<<i);v&=v-1)
            supersets&=incident[index(v)];
        for (Family v=supersets&~(Family{1}<<i);v;v&=v-1) {
            int j=index(v);
            if (i<j || f!=(lines[j]&~b)) omit|=Family{1}<<j;
        }
    }
    if (disjoint>k) return save(false);
    if (omit) return save(can(b,g&~omit,k,white));
    if (disjoint==count(g)) return save(true); // each has two or more free sites
    Mask usedTwice=0;
    Weights weight{};
    for (Family a=g;a;a&=a-1) {
        Mask f=lines[index(a)]&~b;
        if (!white && count(f)==2) {
            if (usedTwice&f) return save(false);
            usedTwice|=f;
        }
        int w=1<<(14-2*count(f));
        for (;f;f&=f-1) weight[index(f)]+=w;
    }
    Mask options=(!white && allBlack)?free:maximal(free,g);
    require(options!=0,"lost every active cell");
    while (options) {
        Mask p=take(options,weight);
        if (white) {
            if (can(b,g&~incident[index(p)],k-1,false)) return save(true);
        } else if (!can(b|p,g,k,true)) return save(false);
    }
    return save(!white);
}
// Ready(g,k): White can finish for k when allowed to move now.
// Against a Black initiation White can spend the unique extra unit,
// or play once while retaining the same option. Always test every Black move.
bool ready(Mask b, Family g,int k) {
    if (k<0) return false;
    if (!g) return true;
    Mask live=0;
    for (Family a=g;a;a&=a-1) live|=lines[index(a)];
    b&=live;
    auto& r=address(joint,b,g,k);
    if (r.g==g && r.b==b && r.tag==k) return r.result;
    auto save=[&](bool ok){
        r={b,g,static_cast<unsigned short>(k),static_cast<unsigned short>(ok)};
        return ok;
    };
    ++flexible;
    if (!can(b,g,k,true)) return save(false);
    if (can(b,g,k,false)) return save(true);
    for (Mask t=live&~b;t;t&=t-1) {
        Mask updated=b|first(t);
        if (can(updated,g,k+1,false)) continue;
        if (k==0) return save(false);
        Weights weights{};
        Mask options=0,forced=0;
        for (Family a=g;a;a&=a-1) {
            Mask f=lines[index(a)]&~updated;
            if (!f) return save(false);
            if (!(f&(f-1))) forced|=f;
            options|=f;
            int w=1<<(14-2*count(f));
            for (;f;f&=f-1) weights[index(f)]+=w;
        }
        if (forced) options=forced;
        bool ok=false;
        while (options) {
            Mask p=take(options,weights);
            if (ready(updated,g&~incident[index(p)],k-1)) {ok=true;break;}
        }
        if (!ok) return save(false);
    }
    return save(true);
}
Mask reflect(Mask z,int mode){
    Mask r=0;
    for (;z;z&=z-1) {
        int i=index(z),x=i%4,y=i/4-6;
        r|=cell(mode&1?3-x:x,mode&2?-1-y:y);
    }
    return r;
}
bool firstOfOrbit(Mask z){
    for (int t=1;t<4;++t) if (reflect(z,t)<z) return false;
    return true;
}
} // namespace
int main(int argc,char**argv) {
    try {
        allBlack=argc==2 && std::string(argv[1])=="--all-black";
        require(argc==1 || allBlack,"usage: seam [--all-black]");
        initialize();
        require(can(0,original&~incident[index(cell(1,-1))],5,false),"white opener");
        require(ready(0,original,6),"no preplacement");
        unsigned classes=0,total=0;
        for (int i=0;i<48;++i) for (int j=i+1;j<48;++j) {
            Mask b=one(i)|one(j);
            ++total;
            if (!firstOfOrbit(b)) continue;
            require(ready(b,original,7),"non-flexible two-stone opening");
            ++classes;
            if (classes%50==0)
                std::cout<<classes<<" classes, "<<nodes<<" ordinary, "<<flexible<<" flexible"<<std::endl;
        }
        require(total==1128 && classes==300,"orbit count");
        // Remove only the four vertical windows beginning at -6.
        // White still cannot finish in five even if allowed to open.
        require(!can(0,original&~incident[index(cell(0,-6))]
                                  &~incident[index(cell(1,-6))]
                                  &~incident[index(cell(2,-6))]
                                  &~incident[index(cell(3,-6))],5,true),
                "one outer row deleted");
        std::fill(ordinary.begin(),ordinary.end(),Entry{});
        std::fill(joint.begin(),joint.end(),Entry{});
        initialize(true);
        require(ready(0,original,6),"six-row strengthening");
        std::cout<<"PASS trimmed lower 6 and clipped upper (flexible, 6)"<<std::endl;
        std::cout<<"PASS 0: cost 6, 2: cost 7, both flexible. "<<total
                 <<" starts, "<<classes<<" classes. allBlack="<<allBlack
                 <<" calls="<<calls<<" evaluated="<<nodes<<" flexible="<<flexible<<std::endl;
    } catch (const std::exception& e) {
        std::cerr<<"REJECT "<<e.what()<<std::endl;
        return 1;
    }
}

