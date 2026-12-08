// Lower pairing-deadline checks for ordinary four-column tiles at heights 12, 14 and 15.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <unordered_map>
#include <vector>
using Mask = std::uint64_t;
#ifndef HEIGHT
#define HEIGHT 14
#endif
constexpr int height = HEIGHT;
static_assert(height == 12 || height == 14 || height == 15, "Supported heights 12, 14 and 15");
constexpr int cellCount = 4 * height;
constexpr Mask board = (Mask(1) << cellCount) - 1;
constexpr int maxRounds = height == 12 ? 6 : 7;
Mask bit(int cell) { return Mask(1) << cell; }
int count(Mask mask) { return __builtin_popcountll(mask); }
int first(Mask mask) { return __builtin_ctzll(mask); }
std::vector<Mask> fourSets;
std::vector<Mask> allGoals;
std::array<Mask, 4> columns{};
std::array<std::vector<Mask>, 4> verticalWindows;
void buildBoard() {
    for (int y = 0; y < height; ++y) fourSets.push_back(Mask(15) << (4 * y));
    for (int y = 0; y + 3 < height; ++y) {
        Mask up = 0, down = 0;
        for (int x = 0; x < 4; ++x) {
            up |= bit(4 * (y + x) + x);
            down |= bit(4 * (y + 3 - x) + x);
        }
        fourSets.push_back(up);
        fourSets.push_back(down);
    }
    for (int x = 0; x < 4; ++x) {
        for (int y = 0; y < height; ++y) columns[x] |= bit(4*y + x);
        for (int y = 0; y + 6 < height; ++y) {
            Mask window = 0;
            for (int j = 0; j < 7; ++j) window |= bit(4*(y+j) + x);
            verticalWindows[x].push_back(window);
        }
    }
}
bool augment(int demand, const std::vector<Mask>& lines,
             std::array<int,cellCount>& owner, Mask& seen) {
    Mask choices = lines[demand] & ~seen;
    while (choices) {
        int cell = first(choices);
        seen |= bit(cell);
        if (owner[cell] < 0 || augment(owner[cell], lines, owner, seen)) {
            owner[cell] = demand;
            return true;
        }
        choices &= ~seen;
    }
    return false;
}
bool allocatable(const std::vector<Mask>& lines) {
    std::array<int,cellCount> owner;
    owner.fill(-1);
    for (int i=0; i<int(lines.size()); ++i) {
        for (int copy=0; copy<2; ++copy) {
            Mask seen=0;
            if (!augment(i,lines,owner,seen)) return false;
        }
    }
    return true;
}
struct Vertical {
    Mask intersection=board;
    int length=0;
    std::array<Mask,height-6> windows{};
};
using Verticals=std::array<Vertical,4>;
bool allocateColumns(int column, int start, int sparePairs, const Verticals& v,
                     std::vector<Mask>& lines) {
    if (column==4) return allocatable(lines);
    const Vertical& family=v[column];
    if (start==family.length) return allocateColumns(column+1,0,sparePairs,v,lines);
    Mask common=board;
    std::array<Mask,height-6> prefix{};
    for (int end=start; end<family.length; ++end) {
        common &= family.windows[end];
        prefix[end]=common;
    }
    for (int end=family.length-1; end>=start; --end) {
        int extra=(end+1<family.length) ? 1 : 0;
        if (extra>sparePairs || count(prefix[end])<2) continue;
        lines.push_back(prefix[end]);
        bool ok=allocateColumns(column,end+1,sparePairs-extra,v,lines);
        lines.pop_back();
        if (ok) return true;
    }
    return false;
}
bool paired(Mask maker, Mask breaker) {
    Mask free=board & ~(maker|breaker);
    std::vector<Mask> lines;
    lines.reserve(fourSets.size()+8);
    for (Mask edge:fourSets) if (!(edge&breaker)) {
        if (count(edge&free)<2) return false;
        lines.push_back(edge&free);
    }
    Verticals v{};
    int liveColumns=0, mandatoryExtras=0;
    for (int x=0; x<4; ++x) {
        for (Mask edge:verticalWindows[x]) if (!(edge&breaker)) {
            Mask holes=edge&free;
            if(count(holes)<2) return false;
            v[x].intersection &= holes;
            v[x].windows[v[x].length++]=holes;
        }
        if (v[x].length) {
            ++liveColumns;
            if(count(v[x].intersection)<2) ++mandatoryExtras;
        }
    }
    int sparePairs=count(free)/2-int(lines.size())-liveColumns;
    if(sparePairs<mandatoryExtras) return false;
    std::sort(lines.begin(),lines.end(),[](Mask a,Mask b) {
        return count(a)<count(b);
    });
    return allocateColumns(0,0,sparePairs,v,lines);
}
struct Position {
    Mask maker, breaker;
    bool operator==(const Position& other) const {
        return maker == other.maker && breaker == other.breaker;
    }
};
struct PositionHash {
    std::size_t operator()(const Position& p) const {
        return (p.maker * 0x7461b6ef22f382cdull) ^ p.breaker;
    }
};
std::unordered_map<Position,bool,PositionHash> memo;
std::uint64_t matchingChecks=0;

// Each lookup entry records transverse targets and vertical windows hit by White.
struct Hit { Mask transverse = 0; Mask vertical = 0; };
constexpr int chunkSize = 15;
constexpr int chunkMask = (1 << chunkSize) - 1;
constexpr int windows = height - 6;
constexpr int windowMask = (1 << windows) - 1;
std::array<std::array<Hit,1 << chunkSize>,4> hits{};
std::array<int,1 << windows> disjointWindows{};
void initCapacity() {
    for (unsigned i=0; i<allGoals.size(); ++i) {
        for (Mask m=allGoals[i]; m; m&=m-1) {
            int v=first(m);
            Hit& entry=hits[v/chunkSize][1 << (v%chunkSize)];
            if (i<fourSets.size()) entry.transverse |= bit(i);
            else entry.vertical |= bit(i-fourSets.size());
        }
    }
    for (auto& table : hits) {
        for (int i=1; i<=chunkMask; ++i) if (i & (i-1)) {
            const Hit& previous=table[i & (i-1)];
            const Hit& last=table[i & -i];
            table[i]={previous.transverse | last.transverse, previous.vertical | last.vertical};
        }
    }
    for (int m=1; m<=windowMask; ++m) {
        int start=first(m);
        disjointWindows[m]=1+disjointWindows[m & ~((1 << (start+7))-1)];
    }
}
int neededPairs(Mask white) {
    Hit covered{};
    for (auto& table : hits) {
        const Hit& fragment=table[white & chunkMask];
        covered.transverse |= fragment.transverse;
        covered.vertical |= fragment.vertical;
        white >>= chunkSize;
    }
    int needed=int(fourSets.size())-count(covered.transverse);
    for (int x=0; x<4; ++x)
        needed+=disjointWindows[(~covered.vertical >> (x*windows)) & windowMask];
    return needed;
}
std::unordered_map<Mask,bool> futureWhite;
// Every transverse target and the chosen disjoint windows in each column
// require different pairs. One more White cell hits at most four of this family.
// If a pairing was reached earlier it can be extended to the deadline by mate replies.
bool enoughPotential(Mask white, int left) {
    if (neededPairs(white)>cellCount/2-maxRounds+4*left) return false;
    if (!left || left>2) return true;
    auto cached=futureWhite.find(white);
    if (cached!=futureWhite.end()) return cached->second;
    bool possible=false;
    for (Mask p=board & ~white; p; p&=p-1) {
        if (enoughPotential(white | (p & -p),left-1)) {possible=true;break;}
    }
    if (futureWhite.size()<400000) futureWhite.emplace(white,possible);
    return possible;
}

bool canStop(Mask maker, Mask breaker);
bool replyExists(Mask maker, Mask breaker) {
    Mask legal = board & ~(maker | breaker);
    // When Maker could complete any four-set next move, B must meet all such
    // single-hole threats. Test all four-cell and seven-cell targets.
    for (Mask edge : allGoals) {
        if (edge & breaker) continue;
        Mask holes = edge & ~maker;
        if (!holes) return false;
        if (count(holes) == 1) legal &= holes;
    }
    std::vector<int> replies;
    std::array<int,cellCount> score{};
    for(Mask e:fourSets) if(!(e&breaker)) {
        int weight=1024+64*count(e&maker);
        for(Mask a=e&legal;a;a&=a-1)score[first(a)]+=weight;
    }
    for(int x=0;x<4;++x) {
        Mask shared=board;
        for(Mask e:verticalWindows[x]) if(!(e&breaker)) shared&=e;
        if(shared!=board) for(Mask a=shared&legal;a;a&=a-1) score[first(a)]+=1100;
    }
    for(Mask a=legal;a;a&=a-1)replies.push_back(first(a));
    std::sort(replies.begin(),replies.end(),[&](int a,int b){
        return score[a]!=score[b]?score[a]>score[b]:a<b;
    });
    for (int cell : replies)
        if (canStop(maker,breaker | bit(cell))) return true;
    return false;
}
bool canStop(Mask maker, Mask breaker) {
    Position p{maker,breaker};
    auto entry = memo.find(p);
    if (entry != memo.end()) return entry->second;
    ++matchingChecks;
    if(!enoughPotential(breaker,maxRounds-count(breaker))) return false;
    if(neededPairs(breaker)<=cellCount/2-count(breaker) && paired(maker,breaker)) return true;
    if (count(breaker) == maxRounds) return false;
    Mask legal = board & ~(maker | breaker);
    std::array<int,cellCount> priority{};
    // Branch ordering only. Every legal Maker move is required.
    for (Mask edge : fourSets) if (!(edge & breaker)) {
        int urgency=16/(count(edge & ~maker));
        for (Mask c=edge & legal; c; c&=c-1) priority[first(c)] += urgency*urgency;
    }
    std::vector<int> choices;
    for (Mask c=legal; c; c&=c-1) choices.push_back(first(c));
    std::sort(choices.begin(),choices.end(),[&](int a,int b){
        return priority[a]!=priority[b] ? priority[a]>priority[b] : a<b;
    });
    for (int cell : choices) {
        if (!replyExists(maker | bit(cell),breaker)) {
            if(memo.size()<400000)memo.emplace(p,false);
            return false;
        }
    }
    if(memo.size()<400000)memo.emplace(p,true);
    return true;
}
int main(int argc, char** argv) {
    buildBoard();
    allGoals = fourSets;
    for (const auto& column : verticalWindows)
        allGoals.insert(allGoals.end(),column.begin(),column.end());

    if (allGoals.size()!=7*height-30) return 2;
    initCapacity();
    constexpr int opening = 4*((height-1)/2)+1;
    std::vector<int> cases;
    if(argc==1) {
        for(int w=0;w<cellCount;++w) if(w!=opening) cases.push_back(w);
    } else for(int i=1;i<argc;++i) {
        char* end=nullptr; long w=std::strtol(argv[i],&end,10);
        if(!*argv[i] || *end || w<0 || w>=cellCount || w==opening) return 2;
        cases.push_back(static_cast<int>(w));
    }
    bool canDefend=false;
    for(int white:cases) {
        memo.clear();
        bool possible=canStop(bit(opening),bit(white));
        canDefend |= possible;
        std::printf("Height %d, first Black %d, first White %d, cutoff %d: %s.\n",
                    height,opening,white,maxRounds,possible ? "White can force a pairing":"White cannot force a pairing");
        std::fflush(stdout);
    }
    std::printf("Position tests: %llu.\n",static_cast<unsigned long long>(matchingChecks));
    return canDefend ? 1 : 0;
}
