// Independently replay prescribed replies; pair-count leaves use an exact test.
// cap.hpp implements the archived one-ended target and private-pair reduction.
#include "strictcap.hpp"
#include <set>
#include <tuple>

bool within(Goals goals,int budget) {
    if (budget<0) return false;
    if (goals.empty()) return true;
    for (Mask g:goals) if (size(g)<2) return false;
    if (!budget) return false;
    // A minimal protecting matching uses at most one pair per goal.
    if (int(goals.size())<=budget) return pairable(goals);
    // A smaller solution must share a pair between two goals.
    std::set<Mask> candidates;
    for (size_t i=0;i<goals.size();++i) for (size_t j=0;j<i;++j)
        for (Mask a=goals[i]&goals[j];a;a&=a-1) for (Mask b=a&(a-1);b;b&=b-1)
            candidates.insert((a&-a)|(b&-b));
    for (Mask p:candidates) {
        Goals rest;
        for (Mask e:goals) if ((e&p)!=p) rest.push_back(e&~p);
        if (within(rest,budget-1)) return true;
    }
    return false;
}

struct Replay {
    std::vector<std::vector<std::pair<int,int>>> tape{1};
    std::set<std::tuple<int,int,int,Goals>> seen;
    size_t edges=0;
    void check(int id,const Goals& goals,int k,int q) {
        require(q>=0,"hitting deadline exceeded");
        if (id==0) {require(within(goals,q),"invalid terminal pair-count");return;}
        require(id>0&&id<int(tape.size()),"invalid node id");
        if(!seen.emplace(id,k,q,goals).second)return;
        require(q>0,"nonterminal at hitting deadline");
        if(!k)require(pairable(goals),"pairing deadline exceeded");
        Mask active=0;
        for(Mask g:goals){require(size(g)>=2,"instant Maker win");active|=g;}
        require(active && size(active)==int(tape[id].size()),"missing Maker continuation");
        size_t branch=0;
        for(Mask moves=active;moves;moves&=moves-1){
            const Mask b=moves&-moves;
            auto [w,child]=tape[id].at(branch++);
            require(0<=w&&w<36&&child>=0&&child<id,"invalid reply or child");
            const Mask white=Mask{1}<<w;
            require((white&active) && b!=white,"reply unavailable");
            Goals after;
            for(Mask g:goals){require((g&~b)!=0,"black already won");if(!(g&white))after.push_back(g&~b);}
            Reduced r=reduce(after);
            check(child,r.goals,std::max(0,k-1-r.pairs),q-1-r.pairs);
            ++edges;
        }
    }

    void file(const Goals& initial,const char* path) {
        std::ifstream f(path);int h,K,Q,b,w,root,rows;
        require(bool(f>>h>>K>>Q>>b>>w>>root>>rows),"bad header");
        require(h>=4&&h<=9&&K>=0&&Q>=0&&b!=w&&b>=0&&w>=0&&b<4*h&&w<4*h,"bad root");
        std::string line;std::getline(f,line);
        for(int i=0;i<rows;++i){
            require(bool(std::getline(f,line)),"truncated tape");std::istringstream s(line);
            int reply,child;char colon;tape.emplace_back();
            while(s>>reply){require(bool(s>>colon>>child)&&colon==':',"bad branch");tape.back().emplace_back(reply,child);}
            require(s.eof(),"bad row");
        }
        require(!std::getline(f,line),"trailing rows");
        Goals live;Mask black=Mask(1)<<b,white=Mask(1)<<w;
        for(Mask g:initial){require(bool(g&~black),"black already won");if(!(g&white)) live.push_back(g&~black);}
        auto start=reduce(live);
        check(root,start.goals,std::max(0,K-1-start.pairs),Q-1-start.pairs);
        std::cout<<h<<" "<<K<<" "<<Q<<" "<<b<<" "<<w<<" "<<seen.size()<<" "<<edges<<std::endl;
    }
};

int main(int argc,char** argv) {
    if(argc<3)return 2;
    try {
        std::ifstream f(argv[1]);Goals g;Mask x;
        while(f>>x){require(x>0,"empty goal");g.push_back(x);}
        require(f.eof(),"malformed family");
        for(int i=2;i<argc;++i){Replay v;v.file(g,argv[i]);}
    } catch(const std::exception& ex){std::cerr<<ex.what()<<std::endl;return 1;}
}
