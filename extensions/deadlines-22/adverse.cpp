// Optional generator for lower-bound advice. See lower.cpp for a
// separate, stand-alone replay on the actual edges.
#define COUNTERPLAY
#include "generate.cpp"
#include <tuple>
struct Tree{
 Engine& bot;
 map<tuple<int,int,vector<U>>,int> known;
 FILE* file;
 int longest=0;
 uint64_t tests=0;
 void visit(Graph g,int k,int q,int depth){
    tests++;longest=max(longest,depth);
    int term=g.compress();
    assert(g.n>0);
    if(term==BLACK||q==0)return;
    g.canonical();
    auto key=make_tuple(k,q,g.list());
    if(known.count(key))return;
    known.emplace(move(key),1);
    Graph::Witness wit;
    if(!k&&!g.exactSimple()&&!g.together(wit,32)){
       fputc(64,file);return;
    }
    int bk=max(k-1,0);
    int scores[64]={};U mates[64]={};
    U candidates=g.options(scores,mates);
    Engine::Order order[64];
    int n=Engine::order(candidates,scores,order);
    // Prefer uncontested forced pairs.
    for(int j=0;j<n;j++){
       int i=order[j].i;
       if(mates[i]&&!((cell(i)|mates[i])&g.twice)){swap(order[0],order[j]);break;}
    }
    for(int j=0;j<n;j++){
       int i=order[j].i;U b=cell(i),W=mates[i]?mates[i]:(g.used^b);
       Engine::Order replies[64];int nr=Engine::order(W,scores,replies);
       bool valid=true;
       for(int l=0;l<nr;l++){
          Graph t;t.move(g,b,cell(replies[l].i));
          int r=bot.solve(t,depth+1,bk,q-1);
          assert(r!=LIMIT);
          if(r>=0){valid=false;break;}
       }
       if(!valid)continue;
       fputc(i,file);
       for(U z=W;z;z&=z-1){
          Graph t;t.move(g,b,low(z));
          visit(t,bk,q-1,depth+1);
       }
       return;
    }
    throw runtime_error("No certificate at depth "+to_string(depth));
 }
};
int main(int argc,char**argv){
 if(argc!=6){cerr<<"usage: adverse height K Q search_bits file"<<endl;return 2;}
 initRanks();
 int h=atoi(argv[1]),k=atoi(argv[2]),q=atoi(argv[3]),bits=atoi(argv[4]);
 assert(h>=4&&h<=16&&0<=k&&k<=q&&q<=2*h&&bits>=10&&bits<=24);
 conf.choose(40,30,20,15,12,10,-1);
 Engine bot(bits);bot.mode=1;bot.budget=1ull<<48;
 bot.light=bot.group=bot.onlyForced=true;
 auto f=endblock(h);
 auto r=bot.solve(f,0,k,q);
 if(r!=BAD){cerr<<"No lower certificate found "<<r<<endl;return 1;}
 cerr<<"rejected at "<<bot.visits<<" visits, making witness"<<endl;
 Tree tree{bot,{},fopen(argv[5],"wb")};
 assert(tree.file);
 tree.visit(endblock(h),k,q,0);
 int e=fclose(tree.file);assert(e==0);
 cout<<"C"<<h<<" lower against "<<k<<" "<<q<<" decisions "<<tree.known.size()<<" nodes "<<tree.tests<<" depth "<<tree.longest<<" sec "<<double(clock())/CLOCKS_PER_SEC<<endl;
}

