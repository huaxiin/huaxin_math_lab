// Independent verifier for joint pairing / hitting deadlines on a one-ended cap.
// The supplied strategy lists one White reply for each currently active Black cell.
// No search for White moves takes place in this program.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Goals = std::vector<Mask>;
int size(Mask mask) { return __builtin_popcountll(mask); }
int index(Mask bit) { return __builtin_ctzll(bit); }
Mask cell(int col, int row) { return Mask{1} << (4*row + col); }
void require(bool ok, const char* text) { if (!ok) throw std::runtime_error(text); }

Goals build_goals(int h) {
    Goals goals;
    for (int row=0;row<h;++row) {
        for (int slope : {-1,0,1}) {
            if (row+3*slope<0 || row+3*slope>=h) continue;
            Mask edge=0;
            for (int x=0;x<4;++x) edge |= cell(x,row+x*slope);
            goals.push_back(edge);
        }
    }
    for (int x=0;x<4;++x) {
        for (int start=0;start+7<=h;++start) {
            Mask edge=0;
            for (int y=start;y<start+7;++y) edge |= cell(x,y);
            goals.push_back(edge);
        }
        Mask four=0;
        for (int y=h-4;y<h;++y) four |= cell(x,y);
        goals.push_back(four);
    }
    auto end=[h](int x,int t){return cell(x,h-1-t);};
    goals.push_back(end(2,0)|end(1,1)|end(0,2));
    goals.push_back(end(1,0)|end(2,1)|end(3,2));
    goals.push_back(end(1,0)|end(0,1));
    return goals;
}

struct Reduced { Goals goals; int pairs=0; };
Reduced reduce(Goals raw) {
    std::sort(raw.begin(),raw.end(),[](Mask a,Mask b) {
        return std::make_pair(size(a),a)<std::make_pair(size(b),b);
    });
    Reduced result;
    for (Mask g:raw)
        if (std::none_of(result.goals.begin(),result.goals.end(),[g](Mask f){return (f&g)==f;}))
            result.goals.push_back(g);
    for (;;) {
        std::array<int,64> multiplicity{};
        for (Mask edge:result.goals) for (;edge;edge&=edge-1)
            ++multiplicity[index(edge)];
        Goals keep;
        for (Mask edge:result.goals) {
            int private_cells=0;
            for (Mask x=edge;x;x&=x-1)
                if (multiplicity[index(x)]==1) ++private_cells;
            if (private_cells>=2 && (size(edge)<=3 || private_cells==size(edge))) ++result.pairs;
            else keep.push_back(edge);
        }
        if (keep.size()==result.goals.size()) return result;
        result.goals.swap(keep);
    }
}

// Try a matching where each live goal gets its own, disjoint pair.
bool augment(int task,const Goals& goals,std::array<int,64>& owner,Mask& visited) {
    for (Mask available=goals[task/2];available;available&=available-1) {
        Mask x=available&-available;
        if (visited&x) continue;
        visited|=x;
        int j=index(x);
        if (owner[j]<0 || augment(owner[j],goals,owner,visited)) {
            owner[j]=task;
            return true;
        }
    }
    return false;
}
bool pairable(const Goals& goals) {
    if (goals.empty()) return true;
    Mask active=0;
    for (Mask g:goals) {
        if (size(g)<2) return false;
        active|=g;
    }
    if (size(active)>=int(2*goals.size())) {
        std::array<int,64> owner;
        owner.fill(-1);
        bool all=true;
        for (int i=0;i<int(2*goals.size());++i) {
            Mask visited=0;
            if (!augment(i,goals,owner,visited)) {all=false;break;}
        }
        if (all) return true;
    }
    // Every other witness reuses some pair on at least two goals.
    for (size_t i=0;i<goals.size();++i) for (size_t j=0;j<i;++j) {
        Mask shared=goals[i]&goals[j];
        for (Mask a=shared;a;a&=a-1) for (Mask b=a&(a-1);b;b&=b-1) {
            Mask pair=(a&-a)|(b&-b);
            Goals next;
            for (Mask g:goals) if ((g&pair)!=pair) next.push_back(g&~pair);
            if (pairable(next)) return true;
        }
    }
    return false;
}

struct Bounds {int k=0,q=0;};
struct Node {
    std::vector<std::pair<int,int>> replies;
    bool used=false;
    Goals state;
    Bounds bound;
};
class Verifier {
    int h;
    std::vector<Node> nodes{1};
    std::uint64_t leaves=0,branches=0,used=0;
    Bounds visit(int id,const Goals& goals) {
        if (id==0) {
            require(pairable(goals),"unpaired terminal");
            ++leaves;
            return {0,int(goals.size())};
        }
        Node& n=nodes.at(id);
        if (n.used) {
            require(n.state==goals,"state differs on reuse");
            return n.bound;
        }
        n.used=true;n.state=goals;++used;
        Mask active=0;
        for (Mask g:goals){require(size(g)>=2,"unsafe state");active|=g;}
        require(size(active)==int(n.replies.size()) && active,"wrong branch count");
        int branch=0;
        bool children_always_paired=true;
        for (Mask cells=active;cells;cells&=cells-1) {
            Mask black=cells&-cells;
            auto [w,child]=n.replies[branch++];
            require(w>=0 && w<4*h && child>=0 && child<id,"invalid step");
            Mask white=Mask{1}<<w;
            require((active&white) && black!=white,"illegal white reply");
            Goals after;
            for (Mask g:goals) {
                require((g&~black)!=0,"black won");
                if (!(g&white)) after.push_back(g&~black);
            }
            Reduced r=reduce(after);
            Bounds sub=visit(child,r.goals);
            children_always_paired &= (sub.k==0);
            n.bound.k=std::max(n.bound.k,sub.k?1+r.pairs+sub.k:1);
            n.bound.q=std::max(n.bound.q,1+r.pairs+sub.q);
            ++branches;
        }
        if (children_always_paired && pairable(goals)) n.bound.k=0;
        return n.bound;
    }
public:
    explicit Verifier(int height):h(height){}
    Bounds run(const char* path) {
        std::ifstream file(path);
        require(bool(file),"missing certificate");
        std::string line;
        while (std::getline(file,line)) {
            std::istringstream row(line);int id;
            require(bool(row>>id) && id==int(nodes.size()),"wrong node ID");
            nodes.emplace_back();
            int w,child;char colon;
            while (row>>w) {
                require(bool(row>>colon>>child) && colon==':',"bad step syntax");
                nodes.back().replies.emplace_back(w,child);
            }
            require(row.eof(),"bad row suffix");
        }
        require(file.eof() && nodes.size()>1,"empty certificate");
        Reduced start=reduce(build_goals(h));
        require(start.pairs==0,"a preallocated root pair is not supported");
        std::ifstream firsts("short_roots.txt");require(bool(firsts),"missing opening roots");
        std::vector<int> expected={0,1,4,5,8,10,15,21,23,24,28,29};
        int i=0,b,w,root; Bounds answer;
        while(firsts>>b>>w>>root){
            require(i<int(expected.size()) && b==expected[i++] && 0<=w && w<4*h && b!=w,"wrong opening");
            require(root>=0 && root<int(nodes.size()),"invalid root node");
            Goals after; for(Mask g:start.goals){
                require((g&~(Mask{1}<<b))!=0,"opening black win");
                if(!(g&(Mask{1}<<w)))after.push_back(g&~(Mask{1}<<b));
            }
            Reduced r=reduce(after);Bounds sub=visit(root,r.goals);
            int k=1+(sub.k?sub.k+r.pairs:0),q=1+r.pairs+sub.q;
            std::cout<<"first "<<b<<" reply "<<w<<" pairing by "<<k<<" all hit by "<<q<<"\n";
            answer.k=std::max(answer.k,k);answer.q=std::max(answer.q,q);
        }
        require(firsts.eof() && i==int(expected.size()),"incomplete root list");
        require(used+1==nodes.size(),"unreachable nodes");
        std::cout<<"height "<<h<<", opening roots "<<i<<", nodes "<<used<<", branches "<<branches
                 <<", leaf branches "<<leaves<<", pairing by "<<answer.k<<", all goals hit by "<<answer.q<<"\n";
        return answer;
    }
};
int main(int argc,char** argv) {
    if(argc!=5) return 2;
    try {
        int h=std::stoi(argv[1]);require(h>=4 && h<=12,"unsupported height");
        Bounds b=Verifier(h).run(argv[2]);
        require(b.k<=std::stoi(argv[3]) && b.q<=std::stoi(argv[4]),"claimed deadline exceeded");
    } catch(const std::exception& e) {std::cerr<<e.what()<<"\n";return 1;}
}
