/*
 * Check whether Breaker can secure a protective pairing by the sixth
 * complete round after Maker opens at (1,6) on the ordinary 4-by-13 tile.
 *
 * Every unblocked row or cross-diagonal needs its own pair. In each column,
 * the surviving seven-windows containing a fixed pair are consecutive in
 * start order, even if some windows were removed. Any cover by pairs yields
 * a partition of that ordered list: choose a pair covering the first yet
 * uncovered window, assign every window up to its last covered window to
 * that pair, and repeat. The chosen pairs are distinct.
 *
 * Conversely, giving each group two free cells in its intersection, and
 * doing the same for each four-set, supplies disjoint pairs exactly when
 * these demands have a bipartite matching. This checker tries every
 * feasible number of groups and every consecutive partition in each column.
 */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <unordered_map>
#include <vector>
using Mask = std::uint64_t;
constexpr int height = 13;
constexpr int cellCount = 4 * height;
constexpr Mask board = (Mask(1) << cellCount) - 1;
int maxRounds = 6;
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
    if (paired(maker,breaker)) return true;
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
            memo.emplace(p,false);
            return false;
        }
    }
    memo.emplace(p,true);
    return true;
}
int main(int argc, char** argv) {
    buildBoard();
    allGoals = fourSets;
    for (const auto& column : verticalWindows)
        allGoals.insert(allGoals.end(),column.begin(),column.end());
    if (allGoals.size()!=61) return 2;
    constexpr int opening = 4*6+1;
    bool canDefend;
    if(argc==1) {
        canDefend=replyExists(bit(opening),0);
        std::printf("4 x 13, Black opens (1,6), cutoff 6: %s.\n",
                    canDefend ? "White can force a pairing" : "White cannot force a pairing");
    } else {
        maxRounds=7;
        canDefend=false;
        for(int i=1;i<argc;++i) {
            char* end=nullptr;
            long white=std::strtol(argv[i], &end, 10);
            if(!*argv[i] || *end || white<0 || white>=cellCount || white==opening) return 2;
            bool result=canStop(bit(opening),bit(static_cast<int>(white)));
            canDefend|=result;
            std::printf("4 x 13, Black (1,6), White (%ld,%ld), cutoff 7: %s.\n",
                        white%4,white/4,
                        result ? "White can force a pairing" : "White cannot force a pairing");
            std::fflush(stdout);
        }
    }
    std::printf("Pairing tests: %llu. Memoized positions: %llu.\n",
        (unsigned long long)matchingChecks, (unsigned long long)memo.size());
    return canDefend ? 1 : 0;
}
