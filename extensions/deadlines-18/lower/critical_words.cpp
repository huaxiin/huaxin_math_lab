// Use the same online rank rule as the counting verifier, with ties by column.
#define main baseline_table_main
#include "verify_sweeps.cpp"
#undef main

void emit(const std::vector<int>& history, int stop, int order) {
    std::cout<<history.size()<<" "<<stop<<" "<<order;
    for(int token:history)std::cout<<" "<<token;
    std::cout<<"\n";
}

void collect(Sweep& g,int k,Cross hits,Columns starts,int rank_sum,
             std::vector<int>& history) {
    int stop=g.stopping(k,hits,starts);
    if(k==g.depth){
        if(stop>=0 && rank_sum+stop>=g.t)emit(history,stop,27); // 0123 in base four
        return;
    }
    int row=g.order[k];
    std::array<int,4> values,columns{0,1,2,3};
    std::array<Columns,4> next_starts;
    std::array<Cross,4> next_hits;
    for(int x=0;x<4;x++){
        next_hits[x]=g.incident[4*row+x];
        next_hits[x][0]|=hits[0]; next_hits[x][1]|=hits[1];
        next_starts[x]=starts; next_starts[x][x]&=~g.white_hits[row];
        values[x]=g.score(k+1,next_hits[x],next_starts[x]);
    }
    std::stable_sort(columns.begin(),columns.end(),[&](int a,int b){return values[a]>values[b];});
    int order=0;
    for(int x:columns)order=4*order+x;
    if(stop>=0 && rank_sum+stop>=g.t)emit(history,stop,order);
    for(int r=0;r<4;r++){
        int x=columns[r];
        if(rank_sum+r+values[x]<g.t)continue;
        history.push_back(4*order+x);
        collect(g,k+1,next_hits[x],next_starts[x],rank_sum+r,history);
        history.pop_back();
    }
}

int main(int argc,char**argv){
    if(argc!=4)return 2;
    Sweep g(std::atoi(argv[1]),std::atoi(argv[2]),std::atoi(argv[3]));
    Mask all=bit(g.h-6)-1;
    std::vector<int> history;
    collect(g,0,{0,0},{all,all,all,all},0,history);
}
