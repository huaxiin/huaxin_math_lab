// Independent minimax check for the nine-round delay on the ordinary
// 4-by-16 tile. Build using g++ -std=c++17 -O3 verify_lower16.cpp -o check.
// The two cache size limits only stop inserting entries; every unresolved
// position is still evaluated. See lower-proof-zh.txt for the two predicates.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using Mask = std::uint64_t;
constexpr int height = 16;
constexpr int cellCount = 4 * height;
constexpr Mask board = ~Mask(0);
int maxRounds = 8;
Mask bit(int cell) { return Mask(1) << cell; }
int count(Mask mask) { return __builtin_popcountll(mask); }
int first(Mask mask) { return __builtin_ctzll(mask); }
std::vector<Mask> fourSets;
std::vector<Mask> allGoals;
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
// Each group of 16 board cells fits in a small lookup table. Store
// which of the 42 transverse targets and 40 vertical windows it hits
// in separate 64-bit words. These are target IDs, not board-cell IDs.
struct Feature {Mask four,vertical;};
std::array<std::array<Feature,65536>,4> features{};
std::array<int,1024> packedCount{};
void initFast() {
  for(int g=0;g<4;++g)for(unsigned m=1;m<65536;++m){
    auto previous=features[g][m&(m-1)];int v=16*g+__builtin_ctz(m);
    if((m&(m-1))==0){
      for(int j=0;j<int(fourSets.size());++j)if(fourSets[j]&bit(v))previous.four |= bit(j);
      for(int x=0;x<4;++x)for(int j=0;j<10;++j)if(verticalWindows[x][j]&bit(v))previous.vertical |= bit(10*x+j);
    }else{ auto one=features[g][m&-m];previous.four|=one.four;previous.vertical|=one.vertical;}
    features[g][m]=previous;
  }
  for(int m=1;m<1024;++m){
    int j=__builtin_ctz((unsigned)m);
    packedCount[m]=1+packedCount[m&~((1<<(j+7))-1)];
  }
}
std::unordered_map<Mask,bool> whiteMemo;
// The 42 transverse targets and an optimal collection of disjoint
// vertical windows in each column meet pairwise in at most one cell.
int packing(Mask w) {
 auto a=features[0][w&65535],b=features[1][(w>>16)&65535],c=features[2][(w>>32)&65535],d=features[3][w>>48];
 Mask v=~(a.vertical|b.vertical|c.vertical|d.vertical);
 return 42-count(a.four|b.four|c.four|d.four)+packedCount[v&1023]+packedCount[(v>>10)&1023]+packedCount[(v>>20)&1023]+packedCount[(v>>30)&1023];
}
// An existing pairing can be extended to a perfect matching on the
// even number of vacant cells. Mate replies can preserve it until
// the final round. A final position therefore needs at least one
// final White set satisfying the capacity bound. Allow hypothetical
// future White placements even on currently Black cells for this test.
bool potential(Mask w,int left) {
 if(packing(w)>32-maxRounds+4*left)return false;
 if(left>2||!left)return true;
 auto it=whiteMemo.find(w);if(it!=whiteMemo.end())return it->second;
 bool ok=false;
 for(Mask p=~w;p;p&=p-1)if(potential(w|(p&-p),left-1)){ok=true;break;}
 if(whiteMemo.size()<400000)whiteMemo[w]=ok;
 return ok;
}
// A suggested Black move affects move ordering only. Every White reply
// is still checked. Wrong, missing or incomplete hints leave the result valid.
int preferred[64][65];
int currentWhite = -1;
bool hasPolicy=false;
std::array<std::unordered_map<Position,int,PositionHash>,64> policy;

bool loadPolicy() {
    auto in=std::fopen("black-policy.tsv","r");
    if(!in)return true;
    char line[180];bool clean=true;
    while(std::fgets(line,sizeof(line),in)) {
        if(line[0]=='#' || line[0]=='\n' || line[0]=='\r')continue;
        int openingWhite,reply;unsigned long long b,w;char leftover;
        if(std::sscanf(line,"%d %llx %llx %d %c",&openingWhite,&b,&w,&reply,&leftover)!=4 ||
           openingWhite<0 || openingWhite>=64 || reply<0 || reply>=64) {
            clean=false;break;
        }
        policy[openingWhite][{static_cast<Mask>(b),static_cast<Mask>(w)}]=reply;
    }
    bool readOk=std::ferror(in)==0;
    std::fclose(in);
    hasPolicy=clean && readOk;
    return hasPolicy;
}
void loadHints() {
    for (auto& row : preferred) std::fill(row, row+65, -1);
    auto in=std::fopen("black-prefix.tsv","r");
    if(!in)return;
    char line[120];
    while(std::fgets(line,sizeof(line),in)) {
        int w,w2,b;
        if(std::sscanf(line,"%d%d%d",&w,&w2,&b)==3 &&
           w>=0 && w<64 && w2>=-1 && w2<64 && b>=0 && b<64)
            preferred[w][w2<0 ? 64 : w2]=b;
    }
    std::fclose(in);
}
int blackHint(Mask maker,Mask breaker) {
    if (currentWhite<0) return -1;
    auto& row=preferred[currentWhite];
    if(count(breaker)==1)return row[64];
    if(count(breaker)!=2 || row[64]<0 || !(maker&bit(row[64])))return -1;
    return row[first(breaker ^ bit(currentWhite))];
}
bool canStop(Mask maker, Mask breaker);
bool replyExists(Mask maker, Mask breaker) {
    Mask legal = board & ~(maker | breaker);
    // A completed target ends play before White can respond. Every
    // one-hole target must receive a White stone immediately.
    for (Mask edge : allGoals) {
        if (edge & breaker) continue;
        Mask holes = edge & ~maker;
        if (!holes) return false;
        if (count(holes) == 1) legal &= holes;
    }
    if(hasPolicy && currentWhite>=0) {
        for(Mask p=legal;p;p&=p-1)
            if(canStop(maker,breaker | (p&-p)))return true;
        return false;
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
    for (int cell : replies) {
        if (canStop(maker,breaker | bit(cell))) return true;
    }
    return false;
}
bool canStop(Mask maker, Mask breaker) {
    Position p{maker,breaker};
    auto entry = memo.find(p);
    if (entry != memo.end()) return entry->second;
    ++matchingChecks;
    int left=maxRounds-count(breaker);
    if(!potential(breaker,left))return false;
    if(packing(breaker)<=32-count(breaker) && paired(maker,breaker)) return true;
    if (count(breaker) == maxRounds) return false;
    Mask legal = board & ~(maker | breaker);
    std::array<int,cellCount> priority{};
    // Branch ordering only. Every legal Maker move is required.
    for (Mask edge : fourSets) if (!(edge & breaker)) {
        int urgency=16/(count(edge & ~maker));
        for (Mask c=edge & legal; c; c&=c-1) priority[first(c)] += urgency*urgency;
    }
    if(hasPolicy && currentWhite>=0) {
        // Only a move is read from the policy. Its legality and all White
        // replies, including every location where White can stop, are checked.
        const auto& overrides=policy[currentWhite];
        auto it=overrides.find(p);
        int selected=first(legal);
        if(it!=overrides.end())selected=it->second;
        else for(Mask c=legal;c;c&=c-1) {
            int cell=first(c);
            if(priority[cell]>priority[selected]) selected=cell;
        }
        if(!(legal&bit(selected)))return true;
        bool possible=replyExists(maker|bit(selected),breaker);
        if(memo.size()<500000)memo.emplace(p,possible);
        return possible;
    }
    std::vector<int> choices;
    for (Mask c=legal; c; c&=c-1) choices.push_back(first(c));
    std::sort(choices.begin(),choices.end(),[&](int a,int b){
        return priority[a]!=priority[b] ? priority[a]>priority[b] : a<b;
    });
    int suggested=blackHint(maker,breaker);
    auto suggestedIt=std::find(choices.begin(),choices.end(),suggested);
    if(suggestedIt!=choices.end())std::rotate(choices.begin(),suggestedIt,suggestedIt+1);
    for (int cell : choices) {
        if (!replyExists(maker | bit(cell),breaker)) {
            if(memo.size()<500000)memo.emplace(p,false);
            return false;
        }
    }
    if(memo.size()<500000)memo.emplace(p,true);
    return true;
}
int main(int argc, char** argv) {
    constexpr int opening = 4*7+1;
    buildBoard();
    allGoals=fourSets;
    for(const auto& column : verticalWindows)
        allGoals.insert(allGoals.end(),column.begin(),column.end());
    if(fourSets.size()!=42 || allGoals.size()!=82) return 2;
    initFast();
    if(!loadPolicy()) {std::fputs("Invalid black-policy.tsv.\n",stderr);return 2;}
    loadHints();
    bool canDefend=false;
    if(argc==2 && std::strcmp(argv[1],"--eight")==0) {
        maxRounds=8;
        canDefend=replyExists(bit(opening),0);
        std::printf("4 x 16, Black (1,7), cutoff 8: %s.\n",
                    canDefend ? "White can force a pairing" : "White cannot force a pairing");
    } else {
        maxRounds=9;
        std::vector<int> cases;
        if(argc==1) {
            for(int w=0; w<cellCount; ++w) if(w!=opening) cases.push_back(w);
        } else {
            for(int i=1;i<argc;++i) {
                char* end=nullptr;
                long w=std::strtol(argv[i],&end,10);
                if(!*argv[i] || *end || w<0 || w>=cellCount || w==opening)return 2;
                cases.push_back(static_cast<int>(w));
            }
        }
        for(int w:cases) {
            // Each conditional start is verified independently. All earlier
            // complete rounds are eligible for the stopping condition.
            currentWhite=w;
            memo.clear();
            auto before=matchingChecks;
            bool possible=canStop(bit(opening),bit(w));
            canDefend|=possible;
            std::printf("First White %d; cutoff 9: %s; %llu position tests.\n",w,
                        possible ? (hasPolicy ? "Black policy failed to certify delay" : "White can force a pairing")
                                 : "White cannot force a pairing",
                        static_cast<unsigned long long>(matchingChecks-before));
            std::fflush(stdout);
        }
    }
    std::printf("Position tests: %llu, cached positions: %llu.\n",
                static_cast<unsigned long long>(matchingChecks),
                static_cast<unsigned long long>(memo.size()));
    return canDefend ? 1 : 0;
}
