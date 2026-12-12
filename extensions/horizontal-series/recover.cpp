// Optional discovery code. A recurrence is accepted only after algebra.py
// independently checks its full vector identity over the integers.
// Input: sparse matrix as emitted by reconstruct.py. Produce one
// Berlekamp--Massey relation for the scalar sequence per prime.
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std;
using u=uint32_t;
using v=uint64_t;
u power(v a,u b,u p){
    v ans=1;
    for(;b;b>>=1,a=a*a%p)if(b&1)ans=ans*a%p;
    return ans;
}
bool prime(u p){
    if(p<2)return 0;
    for(u i=2;i*i<=p;i++)if(p%i==0)return 0;
    return 1;
}
struct Pair{int j;v w;};
int main(int argc,char**argv){
 int n,h;if(argc!=2||scanf("%d%d",&n,&h)!=2||n<1||n>400||h<1||h>10000)return 2;
 vector<vector<Pair>> M(n);
 for(int e=0;e<h;e++){
    int i,j;unsigned long long w;
    if(scanf("%d%d%llu",&i,&j,&w)!=3||i<0||i>=n||j<0||j>=n||w>4294967296ULL)return 2;
    M[i].push_back({j,w});
 }
 int total=atoi(argv[1]);
 if(total<=0||total>600)return 2;
 for(auto &row:M){v s=0;for(auto r:row)s+=r.w;if(s>4294967296ULL)return 2;}
 u p=10000019;
 while(total--){
    for(;!prime(p);p++);
    assert(p<11000000); // 400 squares fit a uint64_t, as do all row sums.
    vector<u> a(2*n+4),x(n,1),y(n);
    for(u t=0;t<a.size();t++){
       a[t]=x[0];
       for(int i=0;i<n;i++){
          v s=0;
          for(auto [j,w]:M[i])s+=x[j]*w;
          y[i]=s%p;
       }
       x.swap(y);
    }
    vector<u> C(2*n+5),B(C),T;C[0]=B[0]=1;
    u b=1;int L=0,m=1;
    for(int j=0;j<(int)a.size();j++){
       v s=0;
       for(int i=0;i<=L;i++)s+=v(C[i])*a[j-i];
       u d=s%p;
       if(!d){m++;continue;}
       T=C;
       v f=v(d)*power(b,p-2,p)%p;
       for(int i=0;i+m<=(int)a.size();i++)if(B[i])C[i+m]=(C[i+m]+p-f*B[i]%p)%p;
       if(2*L<=j){L=j+1-L;B.swap(T);b=d;m=1;}
       else m++;
    }
    printf("%u %d",p,L);
    for(int i=0;i<=L;i++)printf(" %u",C[i]);puts("");
    p++;
 }
}
