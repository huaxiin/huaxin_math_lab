// Exact board-specific solver. The family is the list edge[i]&free, for i in mask.
// Table entries store the complete masks (not probabilistic fingerprints).
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <memory>
#include <cstring>
#include <iostream>
#include <vector>
#include <ctime>
#include <cstdlib>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using U=uint64_t;
static inline U low(U x){return x&-x;}
static inline int pc(U x){return __builtin_popcountll(x);}
static inline int id(U x){return __builtin_ctzll(x);}
static inline U bit(int i){return U(1)<<i;}
static inline U mix64(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
enum Outcome{UNKNOWN=-1,BLACK=0,WHITE=1};
struct Order{int i,s;};
static int sortval(U xs,const int*v,Order *a){
    int n=0;
    for(;xs;xs&=xs-1){
        int i=id(xs),s=v[i],j=n++;
        while(j&&a[j-1].s<s)a[j]=a[j-1],--j;
        a[j]={i,s};
    }
    return n;
}
struct Lookup{
    struct E{U active,avail,sup,stamp;};
    vector<E> mem;
    size_t mask;
    U stamp=0;
    Lookup(int L):mem(size_t(1)<<L),mask(mem.size()-1){}
    E& at(U a,U f){return mem[mix64(a+f*0x9e3779b97f4a7c15ULL)&mask];}
};
struct Stats{
    U visits=0,branch=0,early=0,terminal=0,pairs=0,deletions=0,red=0,tt=0,paired=0,after=0,expanded[65]{};
    void dump(){
        cerr<<"calls "<<branch<<" quick "<<terminal<<" matched "<<paired<<" reduced "<<red<<" cached "<<tt<<" precached "<<after<<" nodes "<<visits<<endl;
        for(int i=0;i<=64;i++)if(expanded[i])cerr<<i<<"="<<expanded[i]<<" ";
        cerr<<endl;
    }
};
struct Engine:Stats{
    U edge[64],link[64],touch[64],other[64],possibly=0,touchable=0,initial=0,universe=0;
    Lookup& ttbl;
    int flags,n;
    int value[12]{},addval[12]{};
    Engine(Lookup&t,int options,int style):ttbl(t),flags(options){
        for(int i=2;i<12;i++)value[i]=addval[i]=2048>>i;
        if(style==0){
            int a[]={0,0,1024,430,195,65,30,15,7,4,2,1},b[]={0,0,1000,600,250,85,35,17,8,4,2,1};
            memcpy(value,a,sizeof(value));memcpy(addval,b,sizeof(addval));
        }else if(style>1){
            int a[]={0,0,700,600,330,120,52,17,6,2,1,0};
            if(style==2){int b[]={0,0,2200,820,342,125,40,12,6,3,1,1};memcpy(a,b,sizeof(a));}
            if(style==3){int b[]={0,0,6000,680,265,90,36,11,5,2,1,0};memcpy(a,b,sizeof(a));}
            for(int q=2;q<12;q++){value[q]=a[q];addval[q]=q>2?a[q-1]-a[q]:a[q];}
            if(style==3)addval[3]=960;
            if(style==4)addval[3]=480;
        }
    }
    void init(const vector<U>&g){
        n=g.size();assert(n<=64);
        initial=universe=touchable=possibly=0;
        fill(link,link+64,U(0));fill(touch,touch+64,U(0));fill(other,other+64,U(0));
        for(int i=0;i<n;i++){
            edge[i]=g[i];initial|=bit(i);universe|=g[i];
            for(U p=g[i];p;p&=p-1)link[id(p)]|=bit(i);
            for(int j=0;j<i;j++)if(pc(g[i]&g[j])>=2)touchable|=bit(i),touch[i]|=bit(j);
        }
        for(int i=0;i<64;i++)for(int j=0;j<64;j++)if(i!=j&&pc(link[i]&link[j])>=2)possibly|=bit(i),other[i]|=bit(j);
        ++ttbl.stamp;
    }
    int readcache(U a,U f,U&sup){
        auto&r=ttbl.at(a,f);
        if(r.stamp!=ttbl.stamp||r.active!=a||r.avail!=f)return UNKNOWN;
        sup=r.sup;return sup?BLACK:WHITE;
    }
    void save(U a,U f,U sup){assert(a&&f);ttbl.at(a,f)={a,f,sup,ttbl.stamp};}
    static inline int deg(U m){return min(pc(m),11);}
    // Cover all demands outside an unsaturated alternating component by pairs.
    int matching(U&A,U&F){
        U owner[64],assigned=0,reach=0;
        auto aug=[&](auto&& self,int i,U&seen)->bool{
            if(U p=(edge[i]&F)&~assigned){
                owner[id(p)]=i;assigned|=low(p);return true;
            }
            for(U p=edge[i]&F&~seen;p;p=edge[i]&F&~seen){
                int j=id(p);seen|=low(p);
                if(self(self,owner[j],seen)){owner[j]=i;return true;}
            }
            return false;
        };
        for(U l=A;l;l&=l-1){
            for(int r=0;r<2;r++){
                U seen=reach;
                if(!aug(aug,id(l),seen))reach=seen;
            }
            if(reach==F)return 0;
        }
        U outside=assigned&~reach,newset=0;
        for(U m=A;m;m&=m-1){
            int i=id(m);
            if(edge[i]&F&~reach){
                int k=0;
                for(U p=edge[i]&outside;p;p&=p-1)if(owner[id(p)]==(U)i)k++;
                assert(k==2);
            }else newset|=low(m);
        }
        if(!reach){++paired;return 1;}
        assert((newset&~A)==0&&newset!=A);
        ++red;A=newset;F=reach;return 2;
    }
    int kernel(U&A,U&F,U&many,U&pair,U&added,U&sup){
        for(;;){
            // Edges that can contain each other must share at least two original cells.
            for(U m=A&touchable;m;m&=m-1){
                int i=id(m);U x=edge[i]&F;
                for(U j=touch[i]&A;j;j&=j-1){
                    U y=edge[id(j)]&F,t=x&y;
                    if(t==y){A^=low(m);break;}
                    if(t==x)A^=low(j);
                }
            }
            U one=0;pair=many=0;
            for(U m=A;m;m&=m-1){
                U e=edge[id(m)]&F;
                if(!(e&(e-1))){sup=added|e;++terminal;return BLACK;}
                if(pc(e)==2){
                    if(pair&e){
                        U p=link[id(pair&e)]&A;
                        for(;p;p&=p-1){
                            U t=edge[id(p)]&F;
                            if(t!=e&&pc(t)==2){
                                sup=added|e|t;++terminal;return BLACK;
                            }
                        }
                        assert(false);
                    }
                    pair|=e;
                }
                many|=e&one;one|=e;
            }
            F=one;
            if(!A){++terminal;return WHITE;}
            U pri=F^many;
            if(pri){
                U gone=0,rem=0;
                for(U p=pri;p;p&=p-1){
                    int i=id(link[id(p)]&A);U e=edge[i]&F;
                    if(pc(e&pri)>1)gone|=bit(i);
                    else if(pc(e)==2){
                        gone|=bit(i);added|=e;rem|=e;
                    }
                }
                if(gone){
                    A^=gone;F&=~rem;++deletions;if(!A){++terminal;return WHITE;}continue;
                }
            }
            if((flags&1)&&2*pc(A)>pc(F)+4&&pc(many)*5>pc(F)*4)return UNKNOWN;
            int x=matching(A,F);
            if(x==1)return WHITE;
            if(!x)return UNKNOWN;
        }
    }
    // For a single candidate reply, identify all black moves for which
    // there is an immediate defensive matching. Reachability from unused
    // vertices by alternating paths describes exactly the exposable cells.
    U flexible(U A,U F){
        if(2*pc(A)>=pc(F))return 0;
        U used=0;
        int owner[64];
        auto aug=[&](auto&&self,int i,U&seen)->bool{
            if(U p=edge[i]&F&~used){
                used|=low(p);owner[id(p)]=i;return true;
            }
            for(U p=edge[i]&F&~seen;p;p=edge[i]&F&~seen){
                int j=id(p);seen|=low(p);
                if(self(self,owner[j],seen)){owner[j]=i;return true;}
            }
            return false;
        };
        for(U k=A;k;k&=k-1)for(int j=0;j<2;j++){
            U seen=0;if(!aug(aug,id(k),seen))return 0;
        }
        U spare=F^used;
        for(;;){
            U init=spare;
            for(U p=F&~spare;p;p&=p-1)
                if(edge[owner[id(p)]]&spare)spare|=low(p);
            if(init==spare)return spare;
        }
    }
    U symreduce(U a,U f,U selected){
        int r=1+(63-__builtin_clzll(f))/4;
        for(int t=1;t<4;t++){
            auto map=[&](U p){
                U v=0;
                for(;p;p&=p-1){
                    int j=id(p),x=j%4,y=j/4;
                    if(t&1)x=3-x;
                    if(t&2)y=r-1-y;
                    v|=bit(x+4*y);
                }return v;
            };
            if(map(f)!=f||map(selected)!=selected)continue;
            bool ok=true;
            for(U m=a;m&&ok;m&=m-1){
                U y=map(edge[id(m)]&f);
                bool seen=false;
                for(U p=a;p&&!seen;p&=p-1)seen=(edge[id(p)]&f)==y;
                ok=seen;
            }
            if(!ok)continue;
            U drop=0;for(U p=selected;p;p&=p-1)if(map(low(p))<low(p))drop|=low(p);
            selected^=drop;
        }
        return selected;
    }
    int solve(U a,U f,U budget,U&sup,int depth=0){
        ++branch;
        if(!a)return WHITE;
        U added=0,many,pairs,cs=0;
        if(flags&64){
            int res=readcache(a,f,cs);
            if(res>=0){++after;sup=cs;return res;}
        }
        int h=kernel(a,f,many,pairs,added,sup);
        if(h>=0)return h;
        if(int res=readcache(a,f,cs);res>=0){
            ++tt;sup=cs|added;return res;
        }
        if(visits>=budget)return UNKNOWN;
        ++visits;++expanded[pc(f)];
        U chosen=many;
        for(U m=many&possibly;m;m&=m-1){
            int j=id(m);U E=link[j]&a;
            for(U p=other[j]&many;p;p&=p-1){
                int k=id(p);U B=link[k]&a;
                if((E&B)==E&&(B!=E||k<j)){chosen^=low(m);break;}
            }
        }
        if(flags&128){
            for(U p=f^chosen;p;p&=p-1){
                U t=link[id(p)]&a;bool ok=false;
                for(U k=chosen;k&&!ok;k&=k-1)ok=!(t&~link[id(k)]);
                assert(ok);
            }
        }
        if(!depth&&(flags&16))chosen=symreduce(a,f,chosen);
        U pending=chosen;assert(chosen);
        int score[64]={};
        for(U t=a;t;t&=t-1){
            U e=edge[id(t)]&f;int q=value[deg(e)];
            for(;e;e&=e-1)score[id(e)]+=q;
        }
        Order bl[64],wl[64];
        int nblack=sortval(chosen,score,bl);
        if(flags&512){
            for(int i=0;i<nblack&&pending;i++){
                int j=bl[i].i;
                if(!(pending&~bit(j)))continue;
                U A=a&~link[j];
                if(2*pc(A)<=pc(f)-2)pending&=~flexible(A,f^bit(j));
            }
            if(!pending){
                ++early;
                save(a,f,0);return WHITE;
            }
        }
        bool pre=(flags&2)&&pc(a)>=12&&budget-visits>1500;
        for(int cycle=pre?0:1;cycle<=1;cycle++){
            for(int i=0;i<nblack;i++){
                int ib=bl[i].i;U b=bit(ib);if(!(pending&b))continue;
                U wset=f^b,touch=link[ib]&a,mate=0;
                if(pairs&b){
                    for(U t=touch;t;t&=t-1){
                        U e=edge[id(t)]&f;
                        if(pc(e)==2){mate=e^b;break;}
                    }
                    assert(mate);wset=mate;
                }
                int nw;
                if(mate){nw=1;wl[0]={id(mate),1};}
                else{
                    int v[64];memcpy(v,score,sizeof(v));
                    for(U t=touch;t;t&=t-1){
                        U e=edge[id(t)]&f;int z=addval[deg(e)];
                        for(e^=b;e;e&=e-1)v[id(e)]+=z;
                    }
                    nw=sortval(wset,v,wl);
                }
                U merged=b|mate,remain=wset;
                bool unknown=false,white=false;
                U lim=cycle?budget:min(budget,visits+(pc(a)<23?U(10):U(80)));
                bool select=cycle&&(!mate)&&(flags&4)&&pc(a)>=14&&lim-visits>1200;
                for(int rep=select?0:1;rep<=1;rep++){
                    for(int j=0;j<nw&&remain;j++){
                        int z=wl[j].i;U w=bit(z);
                        if(!(w&remain))continue;
                        if(!rep&&j>=3)break;
                        U S=0;
                        int r=solve(a&~link[z],f^(w|b),rep?lim:min(lim,visits+U(80)),S,depth+1);
                        if(r==WHITE){white=true;break;}
                        if(r==UNKNOWN){
                            if(rep){unknown=true;break;}
                            continue;
                        }
                        assert(!(S&~(f^(b|w))));
                        merged|=S;
                        if(!(flags&8))remain&=S;
                        remain&=~w;
                    }
                    if(white||unknown||!remain)break;
                }
                if(unknown){if(cycle)return UNKNOWN;continue;}
                if(!white){
                    sup=added|merged;save(a,f,merged);if(!cycle)++early;
                    return BLACK;
                }
                pending^=b;
                if(!depth&&(flags&32))cerr<<"first "<<ib<<" left "<<pc(pending)<<" expanded "<<visits<<" total "<<branch<<" cpu "<<clock()*1./CLOCKS_PER_SEC<<endl;
            }
        }
        assert(!pending);save(a,f,0);return WHITE;
    }
};

int main(int argc,char**argv){
    int L=argc>1?atoi(argv[1]):20;
    int opts=argc>2?atoi(argv[2]):19;
    int style=argc>3?atoi(argv[3]):1;
    assert(L>=10&&L<=25);
    Lookup T(L);
    int n;U budget;
    if(opts&1024){
        // Use one fixed input family for a series of independent positions
        // after the opening (b,w). Cell indices start at zero.
        if(!(cin>>n))return 1;
        assert(n>0&&n<=64);
        vector<U>g(n);
        for(U&e:g){cin>>e;assert(cin&&pc(e)>=2);}
        Engine s(T,opts,style);s.init(g);
        int ib,iw;
        while(cin>>ib>>iw>>budget){
            assert(ib>=0&&ib<64&&iw>=0&&iw<64&&ib!=iw);
            U b=bit(ib),w=bit(iw);assert(s.universe&b);assert(s.universe&w);
            U u=s.visits,j=s.branch,q=s.early,sup=0;
            int r=s.solve(s.initial&~s.link[iw],s.universe^(b|w),u+budget,sup,1);
            cout<<r<<" "<<s.visits-u<<" "<<s.branch-j<<" "<<s.early-q<<" "<<(r==BLACK?sup:0)<<endl;
        }
        return 0;
    }
    while(cin>>n>>budget){
        assert(n>=0&&n<=64);
        vector<U>g(n);
        for(U&e:g){cin>>e;assert(cin);}
        Engine s(T,opts,style);
        s.init(g);U sup=0;
        int r=s.solve(s.initial,s.universe,budget,sup);
        cout<<r<<" "<<s.visits<<" "<<s.branch<<" "<<s.early<<" "<<(r==BLACK?sup:0)<<endl;
        if((opts&256)&&s.visits>=20000)s.dump();
    }
}
