#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using u128=__uint128_t;
using u64=uint64_t;using i64=int64_t;
string dec(u128 x){if(!x)return "0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
struct Pattern{unsigned w,p;constexpr unsigned at(u64 i)const{return (w>>(i%p))&1u;}};
constexpr Pattern pat(const char*s){unsigned w=0,p=0;while(*s){w|=unsigned(*s++-'0')<<p++;}return {w,p};}
constexpr Pattern P=pat("01"),V=pat("10"),J=pat("111"),Z=pat("101"),K=pat("0101"),S=pat("110110"),O=pat("1"),N=pat("0"),NN=pat("00"),OO=pat("11");
struct Segment{Pattern x;u64 n;};
Pattern rotate(Pattern x,unsigned shift){
 unsigned d=shift%x.p;return {((x.w>>d)|(x.w<<(x.p-d)))&((1u<<x.p)-1),x.p};
}
// Compare two finite prefixes of periodic words; lcm <= 36 here.
u64 match(Pattern x,unsigned xo,Pattern y,unsigned yo,u64 n){
 unsigned L=std::lcm(x.p,y.p);unsigned lim=unsigned(min<u64>(L,n));
 if(x.p==y.p&&rotate(x,xo).w==rotate(y,yo).w)return n;
 for(unsigned i=0;i<lim;++i)if(x.at(xo+i)!=y.at(yo+i))return i;
 return n;
}
struct Stack{
 deque<Segment> a;u64 len=0;
 unsigned at(u64 i)const{
   if(i>=len)return 0;
   for(auto&s:a){if(i<s.n)return s.x.at(i);i-=s.n;}
   abort();
 }
 void trim(){
   while(!a.empty()){
     auto &s=a.back();
     if(!s.x.w){len-=s.n;a.pop_back();continue;}
     while(s.n&&!s.x.at(s.n-1)){--s.n;--len;}
     if(s.n)break;
     a.pop_back();
   }
 }
 void drop(u64 n){
   if(n>=len){a.clear();len=0;return;}
   len-=n;
   while(n){
     auto &s=a.front();
     if(n>=s.n){n-=s.n;a.pop_front();}
     else{s.x=rotate(s.x,unsigned(n%s.x.p));s.n-=n;break;}
   }
 }
 void prepend(Pattern x,u64 nrep=1){
   if(!nrep)return;
   assert(nrep<=UINT64_MAX/x.p);
   u64 n=nrep*x.p;assert(n<=UINT64_MAX-len);len+=n;
   Segment s{x,n};
   // Merge when either periodic pattern extends across the boundary.
   while(!a.empty()){
     auto &f=a.front();
     if(match(s.x,unsigned(s.n%s.x.p),f.x,0,f.n)==f.n){s.n+=f.n;a.pop_front();continue;}
     unsigned rev=unsigned((f.x.p-s.n%f.x.p)%f.x.p);
     Pattern y=rotate(f.x,rev);
     if(match(y,0,s.x,0,s.n)==s.n){s.x=y;s.n+=f.n;a.pop_front();continue;}
     if(s.n+f.n<=6){
       unsigned w=0;
       for(u64 i=0;i<s.n;++i)w|=s.x.at(i)<<i;
       for(u64 i=0;i<f.n;++i)w|=f.x.at(i)<<(s.n+i);
       s.x={w,unsigned(s.n+f.n)};s.n+=f.n;a.pop_front();continue;
     }
     break;
   }
   a.push_front(s);trim();
 }
 unsigned pop(){unsigned b=at(0);drop(1);return b;}
 // Number of complete repetitions beginning at offset, with implicit zero suffix.
 // Require a word containing a one; otherwise the answer may be infinite.
 u64 count(Pattern x,u64 off=0)const{
   assert(x.w);
   u64 seen=0;
   for(auto&s:a){
     if(off>=s.n){off-=s.n;continue;}
     u64 avail=s.n-off;
     u64 m=match(s.x,unsigned(off%s.x.p),x,unsigned(seen%x.p),avail);
     seen+=m;off=0;
     if(m<avail)return seen/x.p;
   }
   while(!x.at(seen))++seen;
   return seen/x.p;
 }
 string front(u64 n=80)const{string s;for(u64 i=0;i<min(n,len);++i)s+=char('0'+at(i));return s;}
 string repstr(u64 cap=30)const{string s;u64 z=0;for(auto&r:a){if(z++==cap){s+="...";break;}s+="(";for(unsigned i=0;i<r.x.p;++i)s+=char('0'+r.x.at(i));s+=")^"+to_string(r.n/r.x.p);if(r.n%r.x.p)s+="+"+to_string(r.n%r.x.p);s+=" ";}return s;}
};
struct Machine{
 const int wr[12]={1,0,1,0,0,0,1,1,1,1,1,1};
 const int dr[12]={1,0,1,-1,-1,1,-1,-1,1,1,1,1};
 const int st[12]={1,-1,2,3,1,4,1,2,3,5,3,0};
 Stack L,R;i64 h=0;unsigned q=0,b=0;u128 n=0,limit=(u128)-1;
 u64 counts[16]={};u128 savings[16]={};bool halt=false;
 bool budget(u128 z)const{return z>0&&z<=limit-n;}
 void done(unsigned id,u128 z,i64 shift){h+=shift;++counts[id];savings[id]+=z;n+=z;}
 bool primitive(){
   unsigned i=2*q+b;if(st[i]<0){halt=true;return false;}
   if(dr[i]==1){L.prepend(wr[i]?O:N);b=R.pop();}
   else{R.prepend(wr[i]?O:N);b=L.pop();}
   q=st[i];done(0,1,dr[i]);return true;
 }
 bool macro(){
   u64 k,a,j;u128 z;
   if(q==1&&b==1){
     k=L.count(P);j=L.count(J,2*k);
     if(j){
       a=R.count(V);
       if(R.at(2*a)==0){
         z=(u128)(6*(u128)(k+a)+9)*j;
         if(budget(z)){
           L.drop(2*k+3*j);L.prepend(P,k);
           R.drop(2*a+1);R.prepend(Z,j);R.prepend(N);R.prepend(V,a);
           done(1,z,-i64(3*j));return true;
         }
       }
     }
     if(k>=2&&!L.at(2*k)&&!L.at(2*k+1)&&R.at(0)==0&&R.at(1)==1&&R.at(2)==0&&R.at(3)==1){
       j=k/2;u64 r=k%2;z=(u128)j*(6*(u128)r+6*(u128)j+15);
       if(budget(z)){
         L.drop(2*k+2);L.prepend(O,j);L.prepend(NN);L.prepend(P,r);
         R.drop(4);R.prepend(Z,j);R.prepend(K);
         done(9,z,-i64(3*j));return true;
       }
     }
     if(k&&budget(2*(u128)k)){L.drop(2*k);R.prepend(V,k);done(5,2*(u128)k,-i64(2*k));return true;}
   }
   if(q==2&&b==0){
     k=L.count(V);j=L.count(J,2*k);z=(6*(u128)k+9)*j;
     if(j&&budget(z)){
       L.drop(2*k+3*j);L.prepend(V,k);R.prepend(Z,j);done(2,z,-i64(3*j));return true;
     }
   }
   if(q==2&&b==1){
     k=L.count(V);j=L.count(J,2*k);
     if(j){
       a=R.count(V);
       if(a&&!R.at(2*a)){
         z=(6*(u128)(k+a-1)+9)*j;
         if(budget(z)){
           L.drop(2*k+3*j);L.prepend(V,k);
           R.drop(2*a+1);R.prepend(Z,j);R.prepend(N);R.prepend(V,a);
           done(3,z,-i64(3*j));return true;
         }
       }
     }
     if(R.at(0)==1){
       k=R.count(P,1);
       if(k&&budget(4*(u128)k)){R.drop(2*k);L.prepend(V,k);done(6,4*(u128)k,i64(2*k));return true;}
     }
   }
   if(q==3&&b==0){
     k=L.count(V);j=L.count(J,2*k);
     if(j){
       a=R.count(P);
       if(!R.at(2*a)&&!R.at(2*a+1)){
         z=(6*(u128)(k+a)+15)*j;
         if(budget(z)){
           L.drop(2*k+3*j);L.prepend(V,k);
           R.drop(2*a+2);R.prepend(Z,j);R.prepend(NN);R.prepend(P,a);
           done(4,z,-i64(3*j));return true;
         }
       }
     }
     if(k&&budget(2*(u128)k)){L.drop(2*k);R.prepend(P,k);done(7,2*(u128)k,-i64(2*k));return true;}
   }
   if(q==0&&b==0&&L.at(0)&&L.at(1)){
     j=R.count(S);
     if(j&&budget(14*(u128)j)){
       L.drop(2);L.prepend(P,3*j);L.prepend(OO);R.drop(6*j);done(8,14*(u128)j,i64(6*j));return true;
     }
   }
   return primitive();
 }
 string sig(bool hash=true)const{
   i64 lo=h-i64(L.len),hi=h+i64(R.len);
   uint64_t H=1469598103934665603ULL;
   if(hash&&L.len+R.len<=2000000){
      // Iterate through segments linearly rather than indexing repeatedly.
      for(auto it=L.a.rbegin();it!=L.a.rend();++it)for(u64 j=it->n;j;--j){H^=it->x.at(j-1);H*=1099511628211ULL;}
      H^=b;H*=1099511628211ULL;
      for(auto&s:R.a)for(u64 j=0;j<s.n;++j){H^=s.x.at(j);H*=1099511628211ULL;}
   }
   return dec(n)+" "+char('A'+q)+to_string(b)+" "+to_string(h)+" "+to_string(lo)+" "+to_string(hi)+" "+to_string(H)+(halt?" halt":" live")+" seg="+to_string(L.a.size())+","+to_string(R.a.size());
 }
};
int main(int argc,char**argv){
 Machine m;bool raw=argc>1&&string(argv[1])=="raw";
 if(argc>2){m.limit=0;for(char c:string(argv[2])){assert(c>='0'&&c<='9');m.limit=m.limit*10+(c-'0');}}
 u64 cap=argc>3?stoull(argv[3]):1000000000ULL;
 double secs=argc>4?stod(argv[4]):20;
 u64 i=0,ec=0;auto start=chrono::steady_clock::now();
 for(;i<cap&&m.n<m.limit;++i){
   if(!(raw?m.primitive():m.macro()))break;
   if(!raw&&m.q==0&&!m.b&&m.R.len==1&&m.R.at(0)){
     ++ec;
     if(ec<=15||(ec&(ec-1))==0){
       u64 k=m.L.count(P,2),j=m.L.count(O,2+2*k);
       cout<<"edge "<<ec<<" "<<m.sig(false)<<" P "<<k<<" unary "<<j<<" tail ";
       for(u64 z=2+2*k+j;z<min(m.L.len,2+2*k+j+80);++z)cout<<m.L.at(z);
       cout<<" "<<m.L.repstr(12)<<"\n";
     }
   }
   if((i&65535)==65535&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs)break;
 }
 cout<<"end "<<m.sig()<<" events "<<i<<" edges "<<ec<<"\n";
 for(int i=0;i<16;++i)if(m.counts[i])cout<<i<<" "<<m.counts[i]<<" "<<dec(m.savings[i])<<"\n";
}
