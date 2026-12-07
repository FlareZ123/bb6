// Exact interval-certified F321 small-boundary batch evaluator.
// Compile: g++ -O3 -std=c++17 batch.cpp -lgmpxx -lgmp -o batch
#include <gmpxx.h>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <optional>
#include <stdexcept>
#include <string>
#include <algorithm>
#include <random>
#include <fstream>
using Z=mpz_class;
using N=uint64_t;
struct Map{Z g=1,b=0,l=0; int c=1; N steps=0,n=0;};
static N add(N a,N b){if(a>UINT64_MAX-b)throw std::overflow_error("count");return a+b;}
static size_t bits(const Z& a){return mpz_sizeinbase(a.get_mpz_t(),2);}
static Z floor2(const Z& a,size_t s){Z q;mpz_fdiv_q_2exp(q.get_mpz_t(),a.get_mpz_t(),s);return q;}
static Z ceil2(const Z& a,size_t s){Z q;mpz_cdiv_q_2exp(q.get_mpz_t(),a.get_mpz_t(),s);return q;}
static bool ge(const Z& a,const Z& b,long t,size_t s){return a>=ceil2(t-b,s);}
static Map compose(const Map& a,const Map& b){
 return {b.g*a.g,b.g*a.b+b.b,b.g*a.l+b.l,b.c,add(a.steps,b.steps),add(a.n,b.n)};
}
static std::pair<Z,Z> image(const Map& a,const Z& lo,const Z& hi,size_t s){
 return {a.g*lo+a.b+floor2(a.l,s),a.g*hi+a.b+ceil2(a.l,s)};
}
static Z eval(const Map& a,const Z& u,size_t s){return a.g*u+(a.b<<s)+a.l;}
static std::optional<Map> epoch(const Z& lo,const Z& hi,size_t s,int c,size_t cap=256){
 if(lo<2||hi<lo||(c!=1&&c!=2))return {};
 const long v=c+3;
 size_t h=std::max(s,bits(hi)+s>4?bits(hi)+s-4:0);
 while(!ge((Z(2*v)<<(h-s))-hi,-Z(v)-h,0,s))++h;
 while(h>s&&ge((Z(2*v)<<(h-1-s))-hi,-Z(v)-h+1,0,s))--h;
 if(h&&!ge(lo-(Z(v)<<(h-s)),Z(v)+h-1,1,s))return {};
 Z C=Z(v)+h,B=Z(v)<<(h-s),Q=0,l=0,lv=B,hv=B;
 for(size_t j=0;j<=cap;++j){
  if(ge(lo-2*hv,C-2*l,1,s)){
   Q*=2;B*=2;l*=2;lv*=2;hv*=2;C+=1;
  }else if(ge(4*lv-3*hi,4*l-3*C,-2,s)){
   Q=4*Q+3;B*=4;l=4*l-3*C+6;
   lv=4*lv-3*hi;hv=4*hv-3*lo;C+=6;
   if(!ge(lv,l,6,s)){
    for(int cv=4;cv<=5;++cv)
     if(ge(lv,l,cv,s)&&ge(-hv,-l,-cv,s))
      return Map{Q+1,-B,C-l,cv-3,add(h,j+1),1};
    return {};
   }
  }else if(ge(2*lv-hi,2*l-C,2,s)&&ge(3*lo-4*hv,3*C-4*l,3,s)){
   return Map{4*(Q+1),-4*B,4*(C-l),1+mpz_odd_p(C.get_mpz_t()),add(h,j+1),1};
  }else if(ge(lo-2*hv,C-2*l,-1,s)&&ge(2*lv-hi,2*l-C,1,s)){
   return Map{2*(Q+1),-2*B,2*(C-l)+2,1,add(h,j+1),1};
  }else return {};
 }
 return {};
}
struct Exact{Z u,d;N steps=0;bool halt=false;};
static Exact exact_epoch(Z u,Z d,bool direct=false){
 Z a=u-2;N k=0;
 for(;;){
  if(a>=d+2){
   if(direct){a=a-d-2;d=2*d+3;k=add(k,1);}
   else{
    Z X=a+d+5,V=d+3;
    size_t h=std::max<size_t>(1,bits(X)>bits(V)+1?bits(X)-bits(V)-1:0);
    while(X+h>2*(V<<h))++h;
    while(h>0&&X+h-1<=2*(V<<(h-1)))--h;
    if(!h)throw std::logic_error("bulk high");
    d=(V<<h)-3;a=X+h-d-5;k=add(k,h);
   }
  }else if(a==d+1)return {a+2,d,k,true};
  else if(a==d)return {2*a+6,1,add(k,1),false};
  else if(d>=3*a+1){
   Z aa=4*a+6;d-=3*a;a=std::move(aa);k=add(k,1);
   if(d==1||d==2)return {a+2,d,k,false};
  }else{
   Z t=d-a;return {4*a+8,mpz_even_p(t.get_mpz_t())?2:1,add(k,1),false};
  }
 }
}
struct Batcher{
 size_t prec=24,safety=48,leaf=8;
 N calls=0,leaves=0,retries=0;
 std::optional<Map> child(const Z& lo,const Z& hi,size_t s,int c,N n){
  size_t need=prec*n+safety,cut=bits(hi)>need?bits(hi)-need:0;
  auto q=batch(floor2(lo,cut),ceil2(hi,cut),s+cut,c,n);
  if(!q&&cut){++retries;q=batch(lo,hi,s,c,n);cut=0;}
  if(q&&cut)q->b<<=cut;
  return q;
 }
 std::optional<Map> batch(Z lo,Z hi,size_t s,int c,N n){
  ++calls;
  if(n<=leaf){
   Map a; a.c=c;
   for(N i=0;i<n;++i){
    auto b=epoch(lo,hi,s,a.c);++leaves;
    if(!b)return {};
    auto p=image(*b,lo,hi,s);
    lo=std::move(p.first);hi=std::move(p.second);
    a=compose(a,*b);
   }
   return a;
  }
  N first=n/2;
  auto a=child(lo,hi,s,c,first);
  if(!a)return {};
  auto p=image(*a,lo,hi,s);
  auto b=child(p.first,p.second,s,a->c,n-first);
  if(!b)return {};
  return compose(*a,*b);
 }
 std::optional<std::pair<Z,Map>> run(const Z& u,int c,N n){
  size_t need=prec*n+safety,s=bits(u)>need?bits(u)-need:0;
  auto m=batch(floor2(u,s),ceil2(u,s),s,c,n);
  if(!m)return {};
  Z v=eval(*m,u,s);return std::make_pair(std::move(v),std::move(*m));
 }
};
struct State{Z u=8;int c=1;N n=1,steps=1,batches=0,fallback=0;bool halt=false;Z d=1;};
using Clock=std::chrono::steady_clock;
static double elapsed(Clock::time_point t){return std::chrono::duration<double>(Clock::now()-t).count();}
static void print_state(const State& a,const Batcher& b,double t){
 std::cout<<"n="<<a.n<<" steps="<<a.steps<<" bitlen="<<bits(a.u)<<" phase="<<a.c
  <<" halt="<<a.halt<<" batches="<<a.batches<<" fallback="<<a.fallback
  <<" calls="<<b.calls<<" leaves="<<b.leaves<<" retries="<<b.retries<<" elapsed="<<t
  <<" low64="<<floor2(a.u,0).get_ui()<<std::endl;
}
static State simulate(N target,bool accelerated,size_t prec,N maxbatch,unsigned report,std::string out=""){
 Batcher b;b.prec=prec;State a;
 auto t=Clock::now(),last=t;
 while(a.n<target){
  N n=std::min({maxbatch,target-a.n,std::max<N>(1,bits(a.u)/prec)});
  std::optional<std::pair<Z,Map>> z;
  if(accelerated)while(n>=2){z=b.run(a.u,a.c,n);if(z)break;n/=2;}
  if(z){
   a.u=std::move(z->first);a.c=z->second.c;a.n=add(a.n,z->second.n);
   a.steps=add(a.steps,z->second.steps);++a.batches;
  }else{
   auto q=exact_epoch(a.u,a.c);a.steps=add(a.steps,q.steps);a.u=std::move(q.u);
   if(q.halt){a.halt=true;a.d=q.d;break;}
   a.c=q.d.get_si();++a.n;++a.fallback;
  }
  if(report&&elapsed(last)>=report){print_state(a,b,elapsed(t));last=Clock::now();}
 }
 if(a.halt)std::cout<<"HALT a="<<a.u-2<<" d="<<a.d<<"\n";
 print_state(a,b,elapsed(t));
 if(!out.empty()){std::ofstream f(out,std::ios::binary);if(!f)throw std::runtime_error("output");
  // Portable unsigned big-endian byte string (no leading zero).
  size_t len=(bits(a.u)+7)/8;std::string data(len,'\0');size_t count=0;
  mpz_export(data.data(),&count,1,1,1,0,a.u.get_mpz_t());
  if(count!=len)throw std::logic_error("export");
  f.write(data.data(),count);if(!f)throw std::runtime_error("write");
 }
 return a;
}
static void check(bool b,const char* s){if(!b)throw std::logic_error(s);}
static void test(){
 std::mt19937_64 rng(24381);N pass=0,miss=0;
 for(int i=0;i<5000;++i){
  Z u=2*(2+rng()%8192);int c=1+rng()%2;
  auto a=exact_epoch(u,c),b=exact_epoch(u,c,true);
  check(a.u==b.u&&a.d==b.d&&a.steps==b.steps&&a.halt==b.halt,"exact bulk/direct");
 }
 for(int i=0;i<10000;++i){
  size_t s=rng()%100;Z lo=4+rng()%65536,hi=lo+(rng()%4);int c=1+rng()%2;
  auto m=epoch(lo,hi,s,c);
  if(!m){++miss;continue;}++pass;
  Z l=lo<<s,h=hi<<s;if(mpz_odd_p(l.get_mpz_t()))++l;if(mpz_odd_p(h.get_mpz_t()))--h;
  if(l>h)continue;
  for(const Z& u:{l,h,Z(l+2*floor2(h-l,2))}){
   auto q=exact_epoch(u,c);
   check(!q.halt&&q.u==eval(*m,u,s)&&q.d==m->c&&q.steps==m->steps,"interval");
  }
 }
 for(int i=0;i<300;++i){
  Z u=(Z(1)<<(20+rng()%300))+2*(rng()%1000000);int c=1+rng()%2;N n=1+rng()%30;
  Batcher b;auto m=b.run(u,c,n);if(!m)continue;
  N steps=0;for(N j=0;j<n;++j){auto q=exact_epoch(u,c);check(!q.halt,"batch halt");u=q.u;c=q.d.get_si();steps=add(steps,q.steps);}
  check(m->first==u&&m->second.c==c&&m->second.steps==steps,"batch");
 }
 for(N n:{100,1000,10000}){
  auto a=simulate(n,true,24,8192,0),b=simulate(n,false,24,8192,0);
  check(a.u==b.u&&a.c==b.c&&a.steps==b.steps&&a.halt==b.halt,"root");
 }
 std::cout<<"tests pass "<<pass<<" "<<miss<<std::endl;
}
int main(int argc,char** argv){
 try{
  N n=1000000,maxbatch=1048576;size_t prec=24;unsigned report=0;bool accelerated=true;std::string out;
  for(int i=1;i<argc;++i){
   std::string a=argv[i];
   if(a=="--test"){test();return 0;}
   if(a=="--baseline"){accelerated=false;continue;}
   if(i+1==argc)throw std::invalid_argument(a);
   std::string v=argv[++i];
   if(a=="-n")n=std::stoull(v);else if(a=="--maxbatch")maxbatch=std::stoull(v);
   else if(a=="--precision")prec=std::stoull(v);else if(a=="--report")report=std::stoul(v);
   else if(a=="--output")out=v;else throw std::invalid_argument(a);
  }
  if(n<1||n>1000000000||prec<1||prec>1024||maxbatch<1||maxbatch>100000000)throw std::invalid_argument("limits");
  simulate(n,accelerated,prec,maxbatch,report,out);
 }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}
