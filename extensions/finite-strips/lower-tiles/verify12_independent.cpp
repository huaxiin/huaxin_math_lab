/*
 * Lower bound for the 4x12 tile with Maker opening cell 21 = (1,5).
 * Build: g++ -std=c++17 -O3 verify12_independent.cpp -o verify12
 * Run: ./verify12 6  (or 5 for the shorter horizon).
 *
 * Any surviving row or diagonal requires its own pair. In a column, a pair
 * covers an interval in the ordered list of surviving seven-windows. In
 * any covering family of such intervals, take one covering the first
 * uncovered window, assign it the whole consecutive run it covers from there
 * onwards, and continue after its last window. This produces a partition
 * into consecutive groups, each assigned a distinct pair. Conversely, two
 * distinct, globally disjoint free cells in each group intersection suffice.
 * We enumerate every such partition, matching two cell copies per group.
 * This stopping test is exact; optimistic variants may return a spurious
 * defense on this small instance.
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
constexpr int height = 12;
constexpr int cellCount = 4 * height;
constexpr Mask board = (Mask(1) << cellCount) - 1;
int maxRounds = 6;

Mask bit(int cell) { return Mask(1) << cell; }
int count(Mask mask) { return __builtin_popcountll(mask); }
int first(Mask mask) { return __builtin_ctzll(mask); }

std::vector<Mask> fourSets;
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
    // single-hole threats. Before the sixth reply a seven-set cannot be won.
    for (Mask edge : fourSets) {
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
    for (int p:replies) if (canStop(maker,breaker | bit(p))) return true;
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

int main(int argc,char** argv) {
    if (argc>1) maxRounds=std::atoi(argv[1]);
    if (maxRounds<1 || maxRounds>6) return 2;
    auto start=std::chrono::steady_clock::now();
    buildBoard();
    bool possible=replyExists(bit(21),0);
    std::printf("4x12, Maker (1,5), %d rounds: %s\n",
                maxRounds,possible ? "NOT DISPROVED" : "NO pairing strategy");
    std::printf("matching checks=%llu, memoized internal positions=%llu\n",
                (unsigned long long)matchingChecks,(unsigned long long)memo.size());
    std::printf("wall seconds = %.2f\n",std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());
    return possible ? 1 : 0;
}
