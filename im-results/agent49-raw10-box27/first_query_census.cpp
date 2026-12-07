// Untrusted discovery accelerator, not a proof.
// Build: g++ -O3 -std=c++17 first_query_census.cpp -o census
// Usage: ./census D0 NEXT_SLOT VALUE...  (slot numbering A0=0,...,F1=11)
// stdout: literal rows not resolved within 120 live moves, one CSV row per line.
// stderr: counts per child. Every eventual certificate must still pass Lean.
#include <array>
#include <vector>
#include <iostream>
#include <cstdlib>
#include <algorithm>
using namespace std;
using u128=__uint128_t;
using Row=array<int,12>;
struct C {int q,h;u128 l,r;};
struct R {int tag,i,t;};
u128 mask(int n){return n>=128?~u128(0):(u128(1)<<n)-1;}
R sim(const Row &a){
 constexpr int N=120;
 C hist[N+1];int q=0,h=0;u128 l=0,r=0;
 for(int t=0;t<=N;t++){
   int i=q*2+(int(l)&1),v=a[i];
   if(v<0)return {0,i,t};
   if(v==0)return {1,0,t};
   int lo=h,hi=h;
   for(int j=t-1;j>=0;j--){
     auto &c=hist[j];lo=min(lo,c.h);hi=max(hi,c.h);
     if(c.q!=q)continue;
     if(h>=c.h&&r==c.r&&((l^c.l)&mask(c.h-lo+1))==0)return {2,0,t};
     if(h<=c.h&&l==c.l&&((r^c.r)&mask(hi-c.h))==0)return {2,0,t};
   }
   hist[t]={q,h,l,r};
   // At most 120 live moves, so every occupied cell lies within 121
   // positions of the head. Exact relative stacks fit in 128 bits.
   int n=v-1,w=(n>>1)&1;q=n>>2;
   if(n&1){l=((l>>1)<<2)|(w<<1)|(r&1);r>>=1;h++;}
   else{l>>=1;r=(r<<1)|w;h--;}
 }
 return {3,0,N};
}
int ren(int a){return a>=17&&a<=20?a+4:a>=21&&a<=24?a-4:a;}
bool sym(const Row&a,int s){
 if(s>=8)return false;
 for(int i=0;i<12;i++)if(a[i]!=ren(a[i>=8?i^2:i]))return false;
 return true;
}
long long cnt[4],maxhalt,nodes;
void rec(Row &a){
 nodes++;auto v=sim(a);
 if(v.tag==3){cnt[3]++;for(int i=0;i<12;i++)cout<<(i?",":"")<<a[i];cout<<'\n';return;}
 if(v.tag==1){cnt[1]++;maxhalt=max(maxhalt,(long long)v.t);return;}
 if(v.tag==2){cnt[2]++;return;}
 int nh=0,z=0;for(int a0:a){nh+=a0<0;z+=a0==0;}
 if(nh==1&&!z){cnt[0]++;maxhalt=max(maxhalt,(long long)v.t);return;}
 bool orb=sym(a,v.i);
 for(int j=0;j<(orb?21:25);j++){a[v.i]=j;rec(a);}a[v.i]=-1;
}
int main(int argc,char**argv){
 if(argc<4){cerr<<"Usage: census D0 NEXT_SLOT VALUE...\n";return 2;}
 int d=atoi(argv[1]),s=atoi(argv[2]);
 if(d<1||d>24||s<0||s>=12||s==6){cerr<<"Invalid fixed slot\n";return 2;}
 for(int i=3;i<argc;i++){
  int v=atoi(argv[i]);Row a={8,-1,11,-1,13,13,d,-1,-1,-1,-1,-1};
  if(a[s]!=-1||v<0||v>24){cerr<<"Invalid next transition\n";return 2;}
  a[s]=v;
  nodes=maxhalt=0;for(auto &x:cnt)x=0;
  cerr<<"CHILD "<<d<<"/"<<v<<" slot "<<s<<'\n';rec(a);
  cerr<<"nodes "<<nodes<<" last/halt/cycle/timeout "<<cnt[0]<<" "<<cnt[1]<<" "<<cnt[2]<<" "<<cnt[3]<<" max "<<maxhalt<<'\n';
 }
}
