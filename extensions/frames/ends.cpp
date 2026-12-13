// Counting the *leading* term: enumerate a single finite end continued
// by a specified periodic pattern. All ten columns are bit positions.
// Usage: one line per direction-normalized end: u t fee phase
// u=0,1; t=number of padding rows; the seven digits of phase are indexed
// by depth modulo seven. No SAT library, no precomputed counts.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Count=uint64_t;
static constexpr int FULL=1023, MID=120, SIDE=FULL^MID;
int sizeOf(int x){return __builtin_popcount(unsigned(x));}
int bit(int x){return 1<<x;}
int at(int side,int i){return bit(side ? 6+i : 3-i);}
int level(int n){
    int r=0;
    for(int j=1;j<=3;j++)r|=at(j>n, j>n?4-j:j);
    return r;
}
int flip(int m){
    int v=0;
    for(int j=0;j<10;j++)if(m&bit(j))v|=bit(9-j);
    return v;
}
void need(bool v,const char *s){if(!v)throw runtime_error(s);}

struct Alphabet{
    vector<int> rows;
    vector<int> pads[11];
    int force[1024][8]={},rev[1024]={};
    Alphabet(){
        for(int m=0;m<=FULL;m++){
            rev[m]=flip(m);
            bool ok=true;
            for(int i=0;i<4;i++){
                int z=m&(127<<i);
                if(!z||z==(127<<i))ok=false;
            }
            if(ok)pads[sizeOf(m)].push_back(m);
            if(m&MID)continue;
            bool h=false;
            for(int i=0;i<4;i++)if(((m|MID)&(127<<i))==(127<<i))h=true;
            if(!h)continue;
            rows.push_back(m);
            // D with two side sites inside the free band. At distance d,
            // any absent lower site forces its upper partner to be black.
            for(int s=0;s<2;s++)for(int i=1;i<=3;i++)for(int j=1;i+j<=4;j++)
                if(!(m&at(1-s,j)))force[m][3+i+j]|=at(s,i);
        }
        need(rows.size()==20,"flank alphabet");
    }
};
const Alphabet alph;

struct End {
    int type,t,fee,e,L;
    string phase;
    int buf[66]={};
    int *row=buf+7;
    int lowerNeed[8]={};
    int fixed[8]={}, least[8]={}, later[8]={};
    struct Ray {int start,side;};
    vector<Ray> rays;
    Count count=0;
    void add(int z,int s){
        rays.push_back({z,s});
        for(int j=1;j<=min(3,3-z);j++)
            lowerNeed[z+3+j]|=at(1-s,j);
    }
    int baseFee(){
        if(type){
            need(t>=3&&t<=6,"strengthened end");
            return t==3?20:18+t;
        }
        need(t>=0&&t<=3,"ordinary end");
        return t<2?4:3+t;
    }
    End(int u,int T,int F,string p):type(u),t(T),fee(F),phase(p){
        e=baseFee();
        need(fee>=e&&fee<=e+2&&phase.size()==7,"arguments");
        L=8+14*(fee-e);
        for(int z=0;z<3;z++)for(int s=0;s<2;s++)add(z,s);
        if(type){add(-1,0);add(-1,1);add(-2,1);}
        for(int i=L;i<L+14;i++)row[i]=level(phase[i%7]-'0');
        band(L-1,0,fee-(type?20:4));
    }
    void band(int y,int paid,int slack){
        if(y<0){placeCaps(paid);return;}
        int ones=SIDE,zeros=SIDE;
        for(int i=1;i<=6;i++){ones&=row[y+i];zeros&=~row[y+i];}
        int want=zeros;
        for(int d=5;d<=7;d++)want|=alph.force[row[y+d]][d];
        int ask=y<8?lowerNeed[y]:0;
        int charged=max(0,sizeOf(ask)-3);
        for(int m:alph.rows){
            if((m&ones)||(want&~m))continue;
            int a=sizeOf(m)-3;
            if(y>=8&&paid+a>fee-e)continue;
            int shortfall=sizeOf(ask&~m);
            // 'shortfall' distinct upper flank cells will be necessary.
            // If fewer than three were requested the bound still holds.
            int use=a+shortfall-charged;
            if(use>slack)continue;
            row[y]=m;
            band(y-1,paid+a,slack-use);
        }
    }
    void placeCaps(int paid){
        // No complete earlier long run may precede a charged row of
        // this exterior part. Such a run would be the first long run.
        int n=0;
        for(int i=8;i<L;i++){
            if(sizeOf(row[i])==3)n++;
            else{if(n>=14)return;n=0;}
        }
        if(t==0&&paid!=fee)return;
        for(int j=1;j<=t;j++)fixed[j]=type&&j<=3?MID:0;
        for(auto z:rays){
            int k=0;
            while(k<3&&(row[z.start+4+k]&at(1-z.side,k+1)))k++;
            for(int i=1;i<=3-k;i++){
                int y=z.start-i;
                int p=at(z.side,i);
                if(y>=0){
                    if(!(row[y]&p))return;
                }else{
                    if(-y>t)return;
                    fixed[-y]|=p;
                }
            }
        }
        int left=fee-paid;
        int bound=0;
        for(int d=t;d>0;d--){
            later[d]=bound;
            least[d]=max(sizeOf(fixed[d]),d==1+3*type?2:1);
            bound+=least[d];
        }
        if(left>=bound)pad(1,left);
    }
    // Add one filled row at a time, inspecting every newly finished
    // vertical or sloping window. Each was absent one step earlier.
    void pad(int d,int left){
        if(d>t){
            if(!left)count++;
            return;
        }
        int must=fixed[d],ban=d==1+3*type ? MID:0;
        int ones=SIDE,zeros=SIDE;
        for(int j=1;j<=6;j++){
            ones&=row[j-d];zeros&=~row[j-d];
        }
        must|=zeros;ban|=ones;
        for(int s=0;s<2;s++){
            int bad=0,filled=0;
            for(int x=0;x<4;x++){
                int l=clamp(7-x-d,0,4);
                if(!l)filled|=bit(x);
                if(l<4&&!(type&&(l==3||(s&&l==2))))bad|=bit(x);
            }
            for(int j=1;j<=6;j++){
                int mark=row[j-d];
                if(s)mark=alph.rev[mark];
                bad&=(mark|(j>=d?MID:0))>>j;
                filled&=(FULL^mark)>>j;
            }
            ban|=s?alph.rev[bad]:bad;
            must|=s?alph.rev[filled]:filled;
        }
        if(must&ban)return;
        int lo=max({least[d],sizeOf(must),d==t?left:0});
        int hi=min({left-later[d],10-sizeOf(ban),10});
        for(int q=lo;q<=hi;q++){
            for(int m:alph.pads[q]){
                if((must&~m)||(ban&m))continue;
                row[-d]=m;
                pad(d+1,left-q);
            }
        }
    }
};

int main(){
    ios::sync_with_stdio(false);
    int u,t,b;string p;
    while(cin>>u>>t>>b>>p){
        End E(u,t,b,p);
        cout<<u<<" "<<t<<" "<<b<<" "<<p<<" "<<E.count<<"\n";
    }
}

