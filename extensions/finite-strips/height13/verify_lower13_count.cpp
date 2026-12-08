// An optimistic stopping rule using only forced pairs and a cell count.
// False at the root is sufficient to refute a six-round guarantee.
// Compile with g++ -std=c++17 -O3 and run without arguments.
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
constexpr int maxRounds = 6;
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
std::array<Mask,cellCount> incidence{};
Mask allGoalIds;
bool mayBePairable(Mask maker, Mask breaker) {
    Mask free=board & ~(maker|breaker);
    Mask live=allGoalIds;
    for (Mask w=breaker; w; w&=w-1) live &= ~incidence[first(w)];
    for (;;) {
        Mask occupiedPair=0;
        for (Mask ids=live;ids;ids&=ids-1) {
            Mask holes=free & allGoals[first(ids)];
            if (!(holes & (holes-1))) return false;
            if (count(holes)==2) {occupiedPair=holes;break;}
        }
        if (!occupiedPair) break;
        int a=first(occupiedPair), b=first(occupiedPair&(occupiedPair-1));
        live &= ~(incidence[a]&incidence[b]);
        free ^= occupiedPair;
    }
    if (!live) return true;
    // Each transverse target needs its own pair. Every column with
    // surviving windows needs at least one more pair. With fewer than
    // two cells in their common intersection it needs at least two.
    const int fourCount = static_cast<int>(fourSets.size());
    const Mask fourIds = live & (bit(fourCount)-1);
    int minimumPairs=count(fourIds);
    const Mask windowIds=live ^ fourIds;
    for (int column=0;column<4;++column) {
        const int base=fourCount+column*(height-6);
        Mask remaining=windowIds&((bit(height-6)-1)<<base);
        if (!remaining) continue;
        Mask common=free;
        for (;remaining;remaining&=remaining-1) common &= allGoals[first(remaining)];
        minimumPairs += (count(common)>=2 ? 1 : 2);
    }
    return minimumPairs<=count(free)/2;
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
    // single-hole threats, including all four-cell and seven-cell targets.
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
    for (int cell:replies)
        if(canStop(maker,breaker|bit(cell))) return true;
    return false;
}
bool canStop(Mask maker, Mask breaker) {
    Position p{maker,breaker};
    auto entry = memo.find(p);
    if (entry != memo.end()) return entry->second;
    ++matchingChecks;
    if (mayBePairable(maker,breaker)) return true;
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
int main() {
    buildBoard();
    allGoals=fourSets;
    for(const auto& column:verticalWindows)
        allGoals.insert(allGoals.end(),column.begin(),column.end());
    if(allGoals.size()!=61) return 2;
    for(unsigned i=0;i<allGoals.size();++i)
        for(Mask t=allGoals[i];t;t&=t-1) incidence[first(t)] |= bit(i);
    allGoalIds=bit(allGoals.size())-1;
    bool whiteCanStop=replyExists(bit(4*6+1),0);
    std::printf("Optimistic six-round game: %s.\n",whiteCanStop?"White can stop":"White cannot stop");
    std::printf("Count tests: %llu. Memoized positions: %llu.\n",
        (unsigned long long)matchingChecks,(unsigned long long)memo.size());
    return whiteCanStop?1:0;
}
