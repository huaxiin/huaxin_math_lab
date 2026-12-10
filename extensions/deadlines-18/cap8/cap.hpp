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
            #ifdef STRICT_PRIVATE
            if (private_cells>=2 && private_cells==size(edge)) ++result.pairs;
#else
            if (private_cells>=2 && (size(edge)<=3 || private_cells==size(edge))) ++result.pairs;
#endif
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
