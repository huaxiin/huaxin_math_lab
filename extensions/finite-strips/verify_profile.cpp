// Verify two deadlines for the height 6 and 7 one-ended caps.
// Build: g++ -O3 -std=c++17 verify_profile.cpp -o verify_profile
// Run: verify_profile <raw CAP1 certificate> <extinction deadline>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Cells = std::uint32_t;

Cells bit(int p) { return Cells(1) << p; }
int count(Cells a) { return __builtin_popcount(a); }

struct Verifier {
    FILE* file;
    int height, deadline, extinction;
    Cells board;
    std::vector<Cells> goals;
    std::unordered_set<std::uint64_t> visited;
    unsigned long long nodes = 0, leaves = 0, internal_pairings = 0;
    int byte() { int c = std::fgetc(file); if (c == EOF) throw std::runtime_error("truncated"); return c; }

    void make_goals() {
        for (int y = 0; y < height; ++y)
            goals.push_back(Cells(15) << (4*y));
        for (int slope : {-1, 1}) {
            for (int y = -3; y < height+3; ++y) {
                Cells g = 0;
                bool below = false;
                for (int x = 0; x < 4; ++x) {
                    int row = y + slope*x;
                    if (row < 0) below = true;
                    else if (row < height) g |= bit(4*row+x);
                }
                if (!below && (count(g) >= 3 || (slope == 1 && count(g) == 2)))
                    goals.push_back(g);
            }
        }
        for (int x = 0; x < 4; ++x) {
            Cells last_four = 0;
            for (int row = height-4; row < height; ++row) last_four |= bit(4*row+x);
            goals.push_back(last_four);
            // At these heights each internal seven contains the designated four.
            for (int start = 0; start+7 <= height; ++start) {
                Cells seven = 0;
                for (int j=0; j<7; ++j) seven |= bit(4*(start+j)+x);
                if ((seven & last_four) != last_four) throw std::runtime_error("vertical omission");
            }
        }
    }

    bool augment(int id, const std::vector<Cells>& residual, int owner[], Cells& searched) {
        for (Cells available = residual[id] & ~searched; available; available &= available-1) {
            int p = __builtin_ctz(available);
            if (searched & bit(p)) continue;
            searched |= bit(p);
            if (owner[p] < 0 || augment(owner[p], residual, owner, searched)) {
                owner[p]=id;
                return true;
            }
        }
        return false;
    }

    bool has_pairing(Cells black, Cells white) {
        std::vector<Cells> residual;
        for (Cells goal : goals)
            if (!(goal & white)) residual.push_back(goal & ~black);
        int owner[32];
        std::fill(owner,owner+32,-1);
        for (unsigned j = 0; j < residual.size(); ++j) {
            for (int representative = 0; representative < 2; ++representative) {
                Cells searched = 0;
                if (!augment(j, residual, owner, searched)) return false;
            }
        }
        return true;
    }

    void visit(Cells black, Cells white, int depth) {
        std::uint64_t key = black | (std::uint64_t(white) << (4*height));
        if (!visited.insert(key).second) return;
        Cells free = board & ~(white | black);
        int tag = byte();
        if (tag != 255) {
            std::vector<Cells> pairs;
            for(int i=0;i<tag;++i) {
                int a=byte(), b=byte();
                if (a>=4*height || b>=4*height || a==b) throw std::runtime_error("invalid pair");
                Cells p = bit(a)|bit(b);
                if ((p&free)!=p) throw std::runtime_error("endpoint reuse");
                free ^= p;
                pairs.push_back(p);
            }
            for (Cells goal : goals)
                if (!(goal & white) && std::none_of(pairs.begin(), pairs.end(), [=](Cells p){return (goal&p)==p;}))
                    throw std::runtime_error("uncovered goal");
            if(depth+tag > extinction) throw std::runtime_error("extinction bound");
            ++leaves;
            return;
        }
        if(depth>=extinction) throw std::runtime_error("late branch");
        if(depth>=deadline) {
            if(!has_pairing(black,white)) throw std::runtime_error("late unpaired state");
            ++internal_pairings;
        }
        ++nodes;
        std::vector<int> replies;
        for(Cells moves=free;moves;moves &= moves-1) replies.push_back(byte());
        unsigned index=0;
        for(Cells moves=free;moves;moves &= moves-1) {
            Cells play = moves & -moves;
            Cells next_black = black|play;
            for(Cells goal : goals) if((goal & next_black)==goal) throw std::runtime_error("black won");
            int r = replies[index++];
            if(r>=4*height || !(bit(r)&(free^play))) throw std::runtime_error("invalid white reply");
            visit(next_black,white|bit(r),depth+1);
        }
    }

    void run() {
        for(char c: {'C','A','P','1'}) if(byte()!=c) throw std::runtime_error("header");
        height=byte(); deadline=byte();
        if(height<6 || height>7 || extinction>2*height || deadline>extinction)
            throw std::runtime_error("parameters");
        board=bit(4*height)-1;
        make_goals();
        visit(0,0,0);
        if(std::fgetc(file)!=EOF) throw std::runtime_error("trailing bytes");
        std::printf("Height %d, pairing by %d, all goals hit by %d. Branches %llu, leaves %llu, intermediate pairing checks %llu.\n",
            height,deadline,extinction,nodes,leaves,internal_pairings);
    }
};

int main(int argc,char**argv) {
    if(argc!=3) return 2;
    FILE* input=std::fopen(argv[1],"rb");
    if(!input) return 2;
    try {
        Verifier checker{};
        checker.file=input;
        checker.extinction=std::atoi(argv[2]);
        checker.run();
    }
    catch (const std::exception& e) { std::fprintf(stderr,"%s\n",e.what());return 1; }
    std::fclose(input);
}
