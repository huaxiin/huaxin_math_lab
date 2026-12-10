// Independently replay prescribed replies; pair-count leaves use an exact test.
// cap.hpp implements the archived one-ended target and private-pair reduction.
#include "cap.hpp"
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
            require(0<=w&&w<32&&child>=0&&child<id,"invalid reply or child");
            const Mask white=Mask{1}<<w;
            require((white&active) && b!=white,"reply unavailable");
            Goals after;
            for(Mask g:goals){require((g&~b)!=0,"black already won");if(!(g&white))after.push_back(g&~b);}
            Reduced r=reduce(after);
            check(child,r.goals,std::max(0,k-1-r.pairs),q-1-r.pairs);
            ++edges;
        }
    }
    void file(const char* path,int K,int Q) {
        std::ifstream f(path);int b,w,j,r,root,rows;
        require(bool(f>>b>>w>>j>>r>>root>>rows),"bad header");
        std::set<int> four{b,w,j,r};
        require(four.size()==4 && *four.begin()>=0 && *four.rbegin()<32,"invalid two rounds");
        std::string line;std::getline(f,line);
        for(int i=0;i<rows;++i){
            require(bool(std::getline(f,line)),"truncated tape");std::istringstream s(line);
            int reply,child;char colon;tape.emplace_back();
            while(s>>reply){require(bool(s>>colon>>child)&&colon==':',"bad branch");tape.back().emplace_back(reply,child);}
            require(s.eof(),"bad row");
        }
        require(!std::getline(f,line),"trailing rows");
        Mask black=(Mask{1}<<b)|(Mask{1}<<j),white=(Mask{1}<<w)|(Mask{1}<<r);
        Goals live;
        for(Mask e:build_goals(8)){
            require((e&~(Mask{1}<<b))!=0,"win on first Maker move");
            require((e&(Mask{1}<<w)) || (e&~black),"win on second Maker move");
            if(!(e&white))live.push_back(e&~black);
        }
        Reduced start=reduce(live);
        check(root,start.goals,std::max(0,K-2-start.pairs),Q-2-start.pairs);
        std::cout<<b<<" "<<w<<" "<<j<<" "<<r<<" "<<seen.size()<<" "<<edges<<std::endl;
    }
};
int main(int argc,char** argv){
    if(argc<4)return 2;
    try {for(int i=3;i<argc;++i){Replay v;v.file(argv[i],std::stoi(argv[1]),std::stoi(argv[2]));}}
    catch(const std::exception& ex){std::cerr<<ex.what()<<std::endl;return 1;}
}
