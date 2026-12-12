// Compile in the same directory as generate.cpp.
#define COUNTERPLAY
#include "generate.cpp"

int main(int argc,char**argv){
    if(argc<9||(argc-7)%2!=0) {
        cerr<<"usage: roots H K Q search_bits proof_bits output b1 w1 [b2 w2 ...]\n";return 2;
    }
    int h=atoi(argv[1]),k=atoi(argv[2]),q=atoi(argv[3]);
    int sb=atoi(argv[4]),pb=atoi(argv[5]);
    assert(4<=h&&h<=16&&0<k&&k<=q&&q<=2*h&&sb>6&&sb<=24&&pb>=10&&pb<=23);
    initRanks();conf.choose(40,30,20,15,12,10,-1);
    Engine e(sb);
    e.mode=0;e.light=false;e.onlyForced=false;e.group=false;e.budget=1ULL<<48;
    e.checked.resize(U(1)<<pb);
    e.stream=fopen(argv[6],"wb");assert(e.stream);
    fputc(pb,e.stream);
    Graph root=endblock(h);
    for(int i=7;i<argc;i+=2){
        int b=atoi(argv[i]),w=atoi(argv[i+1]);
        assert(0<=b&&b<4*h&&0<=w&&w<4*h&&b!=w);
        Graph child;
        child.move(root,cell(b),cell(w));
        auto t=e.solve(child,1,k-1,q-1);
        if(t<0){cerr<<"failed opener "<<b<<" "<<w<<endl;return 1;}
        child.move(root,cell(b),cell(w));
        t=e.prove(child,k-1,q-1);
        cerr<<"C"<<h<<" first "<<b<<" "<<w<<" k "<<delay(t)+1<<" q "<<fillTime(t)+1
            <<" nodes "<<e.countChecked<<" refs "<<e.countLinks<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    int err=fclose(e.stream);assert(!err);
}

