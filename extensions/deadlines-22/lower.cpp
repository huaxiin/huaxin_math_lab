// Independent lower-bound verifier.  No solver, no colored-key cache,
// no reduction to an exterior, no heuristic to choose moves.  An
// unordered pairing table is tested by exact enumeration of its pairs.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
using Goals=vector<U>;
using Key=tuple<int,int,Goals>;
set<Key> done;
uint64_t pre=0,branches=0,terminal=0,forced=0,advice=0,reused=0,steps=0;
ifstream input;
void require(bool b,const char*why){if(!b)throw runtime_error(why);}
U cell(int i){return U(1)<<i;}
int card(U v){return __builtin_popcountll(v);}
U head(U v){return v&-v;}
Goals initial(int h){
    Goals a;
    for(int i=0;i<h;i++)a.push_back(U(15)<<(4*i));
    for(int y=0;y<=h-4;y++){
        U left=0,right=0;
        for(int j=0;j<4;j++){
            left|=cell(4*(y+j)+j);right|=cell(4*(y+j)+3-j);
        }
        a.push_back(left);a.push_back(right);
    }
    for(int x=0;x<4;x++){
        for(int y=0;y<=h-7;y++){
            U z=0;
            for(int j=0;j<7;j++)z|=cell(4*(y+j)+x);
            a.push_back(z);
        }
        a.push_back(cell(x)|cell(x+4)|cell(x+8)|cell(x+12));
    }
    a.push_back(cell(1)|cell(4));
    a.push_back(cell(2)|cell(5)|cell(8));
    a.push_back(cell(1)|cell(6)|cell(11));
    return a;
}

// An uncovered goal must acquire a pair from its unused vertices.
// Every legal choice of this pair is explored.
bool hasTable(const Goals& g,U free){
    ++steps;
    if(g.empty())return true;
    U a=0;int best=100;
    for(U e:g){
        U opt=e&free;
        int cnt=card(opt);
        if(cnt<2)return false;
        if(cnt<best){best=cnt;a=opt;}
    }
    for(U x=a;x;x&=x-1)for(U y=x&(x-1);y;y&=y-1){
        U p=head(x)|head(y);
        Goals t;
        for(U e:g)if((e&p)!=p)t.push_back(e);
        if(hasTable(t,free^p))return true;
    }
    return false;
}

void oppose(Goals g,int k,int q){
    ++pre;require(!g.empty(),"all goals already blocked");
    if(q==0){++terminal;return;}
    sort(g.begin(),g.end());
    Goals core;U active=0,small=0;
    for(U e:g){
        bool omit=false;for(U f:core)if((e&f)==f){omit=true;break;}
        if(omit)continue;
        if(card(e)<2){++terminal;return;}
        if(card(e)==2){
            if(small&e){++terminal;return;}
            small|=e;
        }
        core.push_back(e);active|=e;
    }
    Key key(k,q,core);
    if(done.count(key)){++reused;return;}
    int x=input.get();++advice;
    require(x>=0&&x<=64,"invalid record");
    if(x==64){
        require(k==0,"early pairing objection");
        require(!hasTable(core,active),"pairing exists");
        ++terminal;
    }else{
        U b=cell(x);require((active&b)!=0,"illegal attack");
        U W=active^b;
        if(small&b){
            for(U e:core)if((b&e)&&card(e)==2){W=e^b;break;}
            ++forced;
        }
        require(W!=0,"no reply");
        for(U u=W;u;u&=u-1){
            ++branches;U w=head(u);
            Goals child;
            for(U e:core)if(!(e&w))child.push_back(e&~b);
            oppose(std::move(child),max(0,k-1),q-1);
        }
    }
    done.insert(std::move(key));
}
int main(int argc,char**argv){
    try{
        require(argc==5,"usage: lower H K Q certificate");
        int h=atoi(argv[1]),k=atoi(argv[2]),q=atoi(argv[3]);
        require(4<=h&&h<=16&&0<=k&&k<=q&&q<=2*h,"invalid parameters");
        input.open(argv[4],ios::binary);require(input.good(),"missing certificate");
        oppose(initial(h),k,q);
        require(input.peek()==EOF&&!input.bad(),"trailing data or I/O error");
        cout<<"PASS reject C"<<h<<" ("<<k<<","<<q<<") records="<<advice
            <<" states="<<pre<<" replies="<<branches<<" forced="<<forced
            <<" references="<<reused<<" leaves="<<terminal<<" pair-tests="<<steps<<endl;
        return 0;
    } catch(const exception&e){
        cerr<<"REJECT byte "<<advice<<": "<<e.what()<<endl;return 1;
    }
}

