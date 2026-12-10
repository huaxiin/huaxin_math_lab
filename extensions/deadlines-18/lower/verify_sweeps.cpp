// Build with g++ -O3 -std=c++17 verify_sweeps.cpp -o verify_sweeps
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
using Cross = std::array<Mask, 2>;
using Columns = std::array<Mask, 4>;
using Costs = std::array<int, 24>;
struct Stop { int black, extra_on_ends, middle_pairs, end_vacancies; };
int bits(Mask value) { return __builtin_popcountll(value); }
int count(Cross v) { return bits(v[0])+bits(v[1]); }
Mask bit(int x) { return Mask{1}<<x; }

struct Sweep {
    int h, t, top_rows, depth=-1;
    std::vector<int> order;
    std::vector<Cross> incident, contained;
    std::vector<Mask> white_hits;
    std::vector<std::vector<Stop>> stops;
    std::unordered_map<Mask,Costs> memo;
    std::array<int,4> first{};
    int transverse=0;
    Sweep(int h_, int t_, int top):h(h_),t(t_),top_rows(top),incident(4*h),
        contained(t+1),white_hits(h),stops(t+1) {
        if(h<7 || h>36 || t<1 || t>23 || h-t<7 || top<0 || top>h)
            throw std::runtime_error("unsupported parameters");
        for(int i=0;i<top;i++)order.push_back(h-1-i);
        for(int i=0;i<h-top;i++)order.push_back(i);
        std::vector<int> row_rank(h);
        for(int i=0;i<h;i++)row_rank[order[i]]=i;
        for(int step:{-1,0,1})for(int y=0;y<h;y++){
            int end=y+3*step;
            if(end<0 || end>=h)continue;
            int last=0,word=transverse/64;
            Mask mask=bit(transverse%64);
            for(int x=0;x<4;x++){
                int row=y+step*x;
                last=std::max(last,row_rank[row]);
                incident[4*row+x][word]|=mask;
            }
            for(int k=last+1;k<=t;k++)contained[k][word]|=mask;
            ++transverse;
        }
        for(int start=0;start<h-6;start++)for(int j=0;j<7;j++)
            white_hits[start+j]|=bit(start);
        for(int k=0;k<=t;k++){
            int n=h-k;
            Mask middle=bit(n-6)-1;
            for(int b=2;b>=0;b--)for(int a=0;a<=t-k;a++){
                int s=t-k-a;
                int vacancies=3*k-t+b-a;
                if(3*k+b<t || vacancies<0)continue;
                int pairs=four_columns({middle,middle,middle,middle},s);
                if(2*(3*n-6-3*s+pairs)>4*n-s-b)continue;
                stops[k].push_back({b,a,pairs,vacancies});
                depth=k;
            }
        }
    }

    const Costs& column(Mask starts){
        auto old=memo.find(starts);
        if(old!=memo.end())return old->second;
        Costs result{};
        if(starts){
            int first_start=__builtin_ctzll(starts);
            const auto& use_pair=column(starts&~(Mask{63}<<first_start));
            const auto& use_white=column(starts&~(Mask{127}<<first_start));
            result[0]=1+use_pair[0];
            for(int i=1;i<=t;i++)result[i]=std::min(1+use_pair[i],use_white[i-1]);
        }
        return memo.emplace(starts,result).first->second;
    }

    int four_columns(Columns starts,int white_budget){
        Costs current{},next{};
        for(Mask s:starts){
            const auto& need=column(s);
            for(int j=0;j<=white_budget;j++){
                next[j]=1000;
                for(int a=0;a<=j;a++)next[j]=std::min(next[j],current[j-a]+need[a]);
            }
            std::swap(current,next);
        }
        return current[white_budget];
    }

    int stopping(int k,Cross hits,Columns starts){
        if(stops[k].empty())return -1000;
        int u=t-k, capacity=2*h-t, live=transverse-count(hits)-3*u;
        int unhit_starts=0;
        for(Mask s:starts)unhit_starts+=bits(s);
        if(live+(std::max(0,unhit_starts-7*u)+5)/6>capacity)return -1000;
        int unhit_end=bits(contained[k][0]&~hits[0])+bits(contained[k][1]&~hits[1]);
        int vertical=-1;
        for(Stop opt:stops[k]){
            int a=opt.extra_on_ends;
            if(2*(unhit_end-2*a)>opt.end_vacancies ||
               live+a+opt.middle_pairs>capacity)continue;
            if(vertical<0)vertical=four_columns(starts,u);
            if(live+a+vertical<=capacity)return opt.black;
        }
        return -1000;
    }

    int score(int k,Cross hits,Columns starts){
        int result=stopping(k,hits,starts);
        if(k==depth)return result;
        std::array<int,4> child;
        int row=order[k];
        for(int x=0;x<4;x++){
            Cross next=incident[4*row+x];
            next[0]|=hits[0];next[1]|=hits[1];
            Columns after=starts;
            after[x]&=~white_hits[row];
            child[x]=score(k+1,next,after);
        }
        if(k==0)first=child;
        std::sort(child.rbegin(),child.rend());
        for(int rank=0;rank<4;rank++)result=std::max(result,rank+child[rank]);
        return result;
    }

    int root(){
        if(depth<0)return -1000;
        Mask starts=bit(h-6)-1;
        return score(0,{0,0},{starts,starts,starts,starts});
    }
};

int main(){
    // h, tested round, number of top rows before sweeping from the bottom,
    // expected root score. Height 22 is included as a previously known check.
    for(auto [h,t,top,expected]:std::vector<std::tuple<int,int,int,int>>{
        {21,11,2,10},{22,11,0,10},{23,12,2,7},{24,13,2,11},
        {25,13,0,12},{26,14,4,13},{27,14,0,12},{28,15,0,13},
        {29,16,2,14},{30,16,2,8},{31,17,2,12},{32,18,2,16},
        {33,18,0,17},{34,19,2,16},{35,20,2,18}}){
        Sweep game(h,t,top);
        int root=game.root();
        std::cout<<h<<" "<<t<<" "<<top<<" "<<root<<" <= "<<t-1<<"\n";
        if(root!=expected || root>=t)return 1;
    }
    return 0;
}
