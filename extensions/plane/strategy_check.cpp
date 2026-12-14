// Standalone checker for the alternating 4x9 defence, C++17.
// No search engine, table of game values, digest, or hash lookup is used.
// Input is the binary postorder proof, e.g. ./check braid.dat.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint64_t;
using Id=uint32_t;
U bit(int j){return U(1)<<j;}
int low(U a){return __builtin_ctzll(a);}
int size(U a){return __builtin_popcountll(a);}
void require(bool ok,const char* reason){
    if(!ok){std::fprintf(stderr,"REJECT: %s\n",reason);std::exit(1);}
}

std::vector<U> board(){
    std::vector<U> G;
    for(int y=0;y<9;y++)G.push_back(U(15)<<(4*y));
    for(int x=0;x<4;x++){
        U first=0,last=0;
        for(int y=0;y<9;y++)(y<(x<2?4:5)?first:last)|=bit(x+4*y);
        G.push_back(first);G.push_back(last);
    }
    for(int y=0;y<6;y++){
        U up=0,down=0;
        for(int i=0;i<4;i++){up|=bit(4*y+5*i);down|=bit(4*y+3+3*i);}
        G.push_back(up);G.push_back(down);
    }
    G.push_back(bit(2)|bit(5)|bit(8));
    G.push_back(bit(1)|bit(6)|bit(11));
    G.push_back(bit(24)|bit(29)|bit(34));
    G.push_back(bit(1)|bit(4));G.push_back(bit(27)|bit(30));
    std::sort(G.begin(),G.end());
    require(G.size()==34,"board");
    return G;
}

struct State{U targets,cells;};
const std::vector<U> G=board();
const U ALL=bit(34)-1, EMPTY_BOARD=bit(36)-1;
U through[36]={};
std::vector<State> proved;
U checks=0,pairs=0,leaves=0,dominated=0,branches=0;

// From (A,F) it suffices to prove (R,T) if R and T are subsets of A and F
// and each discarded target is assigned two distinct unused cells outside T.
// We find and then explicitly check such a matching. A target assigned two
// cells is defended by pairing them. Extra cells of retained targets can be
// ignored, since deleting them makes the defender's job harder.
void suffices(U A,U F,Id ref){
    require(ref<proved.size(),"forward or invalid reference");
    ++checks;leaves+=ref==0;
    U R=proved[ref].targets,T=proved[ref].cells;
    require((R&~A)==0&&(T&~F)==0,"not a subproblem");
    U removed=A&~R,space=F&~T;
    if(!removed)return;
    int owner[36];U occupied=0;
    auto place=[&](auto&&self,int i,U&visited)->bool{
        U candidates=G[i]&space;
        if(U free=candidates&~occupied){
            int c=low(free);occupied|=bit(c);owner[c]=i;
            return true;
        }
        while(candidates&~visited){
            int c=low(candidates&~visited);visited|=bit(c);
            if(self(self,owner[c],visited)){owner[c]=i;return true;}
        }
        return false;
    };
    for(U m=removed;m;m&=m-1)for(int j=0;j<2;j++){
        U visited=0;
        require(place(place,low(m),visited),"no disjoint pairs");
    }
    unsigned char count[34]={};
    for(U m=occupied;m;m&=m-1){
        int c=low(m),i=owner[c];
        require((removed&bit(i))&&(G[i]&space&bit(c)),"illegal pair");
        ++count[i];
    }
    for(U m=removed;m;m&=m-1)require(count[low(m)]==2,"bad assignment");
    pairs+=size(removed);
}

std::FILE* file;
int byte(){
    int t=std::fgetc(file);require(t>=0,"truncated proof");return t;
}
Id integer(){
    Id v=0;
    for(int j=0;j<4;j++)v|=Id(byte())<<(8*j);
    return v;
}
U mask(){
    U a=integer();return a|(U(integer())<<32);
}

void node(){
    U A=mask(),F=mask();
    require(A&&!(A&~ALL)&&F&&!(F&~EMPTY_BOARD),"invalid masks");
    U used=0,many=0;
    for(U m=A;m;m&=m-1){
        U e=G[low(m)]&F;
        require(size(e)>=2,"immediate loss");
        many|=used&e;used|=e;
    }
    require(used==F,"unused cells");
    // For a private black cell x, a verified move y of the same target
    // dominates x. Swap x and y in the continuation of the reply to y.
    for(U m=A;m;m&=m-1)require((G[low(m)]&many)!=0,"undominated private move");
    require(byte()==size(many),"number of responses");
    dominated+=size(F^many);
    for(U m=many;m;m&=m-1){
        int b=low(m),code=byte(),w=code&127;
        require(w<36&&b!=w&&(F&bit(w)),"illegal response");
        Id ref=(code&128)?integer():0;
        suffices(A&~through[w],F&~(bit(b)|bit(w)),ref);
        ++branches;
    }
    proved.push_back({A,F});
}

int main(int argc,char**argv){
    require(argc==2,"give the proof file as the only argument");
    file=std::fopen(argv[1],"rb");require(file!=nullptr,"open file");
    for(int j=0;j<36;j++)for(int i=0;i<34;i++)if(bit(j)&G[i])through[j]|=bit(i);
    Id n=integer();require(n<=30000000,"proof too large");
    proved.reserve(n+1);proved.push_back({0,0});
    for(Id i=0;i<n;i++)node();
    require(integer()==36,"must cover every first move");
    U openings=0;
    for(int i=0;i<36;i++){
        Id q=integer(),ref=integer();
        int b=q/64,w=q%64;
        require(b<36&&w<36&&b!=w,"illegal first response");
        require(!(openings&bit(b)),"duplicate first move");
        openings|=bit(b);
        suffices(ALL&~through[w],EMPTY_BOARD&~(bit(b)|bit(w)),ref);
    }
    require(openings==EMPTY_BOARD,"missing first moves");
    require(std::fgetc(file)==EOF&&!std::ferror(file),"trailing data or I/O error");
    std::fclose(file);
    std::printf("PASS 34 goals, 36 openings, %u nodes, %llu branches, %llu private moves, %llu complete pairings, %llu disjoint pairs, %llu checks\n",
        n,(unsigned long long)branches,(unsigned long long)dominated,
        (unsigned long long)leaves,(unsigned long long)pairs,(unsigned long long)checks);
}
