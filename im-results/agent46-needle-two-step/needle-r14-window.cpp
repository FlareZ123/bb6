#include "window-product.hpp"
#include "needle-jacobi.hpp"
#include "../agent20-needle-coprime/needle-modular.hpp"
#include <iostream>
#include <chrono>
#include <array>
#include <cstdlib>
namespace nw=needle_window;namespace nm=needle_modular;
using U=unsigned long;using Z=mpz_class;
constexpr U r=14,N=22876792454961UL,a=11438396227483UL,n=320275094369524UL,E=n+a;
constexpr U maxIndex=9600000,windowThreshold=2500000;
// Exact canonical reduction for small denominators; for m>=8 folding to
// |z|<2^m is sufficient for the zero-divisibility test.
static void reduce(Z& z,U m,const Z& D){if(m<8)z%=D;else nm::fold(z,m);}
static Z mul(Z x,const Z& y,U m,const Z& D){x*=y;reduce(x,m,D);return x;}
// Compute A=2^a once. A^28 screens the terminal; A^29 is shared by the
// multiplied feeder condition. Neither test divides by A+3 modulo D.
static std::array<bool,2> direct(U m,nm::Cache& cache,bool t,bool f){
  Z D=nw::pow2(m)+3,A=nm::red(a,m,D,cache);reduce(A,m,D);
  Z A2=mul(A,A,m,D),A4=mul(A2,A2,m,D),A8=mul(A4,A4,m,D),A16=mul(A8,A8,m,D),A24=mul(A16,A8,m,D),A28=mul(A24,A4,m,D),C=5-2*Z(m);
  Z T=A28+C,F=0;if(t)reduce(T,m,D);
  if(f){F=mul(A28,A,m,D)+(C-Z(N))*A+3*C;reduce(F,m,D);}
  if(f&&F==0){Z P=0,Nine=1;for(U i=0;i<r;i++){P=(A*A*P+Nine*(A-3))%D;Nine*=9;}F=(A*P+C)%D;}
  // In the entire ordinary scan range m<=9.6e6, n=28a exceeds m by
  // >10^14. The terminal and feeder cofactors, if integral, are >=3.
  return {t&&T==0,f&&F==0};
}
static void selftest(){
  gmp_randclass rng(gmp_randinit_mt);rng.seed(462026);U retry=0;
  for(U i=0;i<20000;i++){Z p=rng.get_z_bits(1+i%3000),f=rng.get_z_bits(1+i%997),x=p*f;U off=i*97%4200,w=1+i*31%250;assert(nw::product_window(p,f,off,w,&retry)==nw::window(x,off,w));}
  Z p=((nw::pow2(18)-1)/3<<100)+(nw::pow2(100)-1),f=3;
  assert(nw::product_window(p,f,118,64,&retry)==nw::window(p*f,118,64)&&retry>0);
  nw::Cache c1(32),c2(32),cc(32);U rejects=0,yes=0,inc=0;
  for(U i=0;i<5000;i++){U m=16+i%300,q=1+i*31%4000,j=i*17%1000,s=i*13%m,t=i*19%m;Z D=nw::pow2(m)+3,C=Z(i%997)-500,cp=nw::power3(q),cq=nw::power3(j),b=-7,aa=2;if(q&1)cp=-cp;if(j&1)cq=-cq;Z S=aa*(cp<<s)+b*(cq<<t)+C;if(i%3==0){Z d=S%D;C-=d;S-=d;}bool hit=mpz_divisible_p(S.get_mpz_t(),D.get_mpz_t());yes+=hit;auto v=nw::test(m,{{q,s,aa,&c1},{j,t,b,&c2},{0,0,C,&cc}});if(v==nw::Verdict::reject){assert(!hit);rejects++;}if(v==nw::Verdict::inconclusive)inc++;}
  nm::Cache dc;for(U m=1;m<=2000;m++){Z D=nw::pow2(m)+3,A,T,P=0,Nine=1,C=5-2*Z(m),two=2;mpz_powm_ui(A.get_mpz_t(),two.get_mpz_t(),a,D.get_mpz_t());mpz_powm_ui(T.get_mpz_t(),two.get_mpz_t(),n,D.get_mpz_t());for(U i=0;i<r;i++){P=(A*A*P+Nine*(A-3))%D;Nine*=9;}Z S=A*P+C;T+=C;auto h=direct(m,dc,true,true);assert(h[0]==bool(mpz_divisible_p(T.get_mpz_t(),D.get_mpz_t()))&&h[1]==bool(mpz_divisible_p(S.get_mpz_t(),D.get_mpz_t())));}
  std::cout<<"SELFTEST product=20000 carry_retries="<<retry<<" screen=5000 divisible="<<yes<<" rejects="<<rejects<<" inconclusive="<<inc<<" direct=2000\n";
}
int main(int argc,char**argv){
  if(argc==2&&std::string(argv[1])=="--selftest"){selftest();return 0;}
  if(argc!=4){std::cerr<<"usage: scan LO HI PRIME_LIMIT\n";return 2;}
  U lo=std::stoul(argv[1]),hi=std::stoul(argv[2]),lim=std::stoul(argv[3]);assert(lo>=1&&lo<=hi&&hi<=maxIndex&&lim>=5&&lim<=10000000);
  auto start=std::chrono::steady_clock::now();std::vector<unsigned char> mark(hi-lo+1);std::vector<uint32_t> spf(lim+1);
  for(U p=2;p<=lim;p++)if(!spf[p]){spf[p]=p;if(p<=lim/p)for(U j=p*p;j<=lim;j+=p)if(!spf[j])spf[j]=p;}
  for(U p=5;p<=lim;p++)if(spf[p]==p){auto [period,sol]=nm::order_log(p,spf);if(sol==period)continue;U t=nm::powmod(2,n,p),f=nm::apmod(r,a,p),first=lo+(sol+period-lo%period)%period;for(U m=first;m<=hi;m+=period){U C=(5+p-2*(m%p)%p)%p;if((t+C)%p)mark[m-lo]|=1;if((f+C)%p)mark[m-lo]|=2;}}
  std::array<std::array<U,5>,2> counts{}; // prime, Jacobi, window, direct rejection, parent
  nw::Cache t1(4096),f1(4096),f2(4096),cc(4096);nm::Cache dc;
  auto visit=[&](U m,bool useWindow){
    bool active[2]={true,true};Z C=5-2*Z(m);
    for(int j=0;j<2;j++)if(mark[m-lo]&(1<<j)){counts[j][0]++;active[j]=false;}
    if(active[0]&&!needle_jacobi::terminal_maybe(n,m)){counts[0][1]++;active[0]=false;}
    if(useWindow){
      if(active[0]&&nw::test(m,{{n/m,n%m,1,&t1},{0,0,C,&cc}})==nw::Verdict::reject){counts[0][2]++;active[0]=false;}
      if(active[1]&&nw::test(m,{{E/m,E%m,1,&f1},{a/m,a%m,C-Z(N),&f2},{0,0,3*C,&cc}})==nw::Verdict::reject){counts[1][2]++;active[1]=false;}
    }
    if(active[0]||active[1]){auto h=direct(m,dc,active[0],active[1]);for(int j=0;j<2;j++)if(active[j]){if(h[j]){counts[j][4]++;std::cout<<"PARENT "<<j<<" "<<m<<"\n";}else counts[j][3]++;}}
  };
  U cut=std::min(hi,windowThreshold-1);for(U m=lo;m<=cut;m++){visit(m,false);if(m%10000==0)std::cerr<<"PROGRESS ascending "<<m<<"\n";}
  U begin=std::max(lo,windowThreshold);for(U m=hi;m>=begin&&m>=1;m--){visit(m,true);if(m%10000==0)std::cerr<<"PROGRESS descending "<<m<<"\n";}
  for(int j=0;j<2;j++){U total=0;for(U z:counts[j])total+=z;assert(total==hi-lo+1);std::cout<<"WINDOW_COUNTS "<<j<<" "<<lo<<" "<<hi;for(U z:counts[j])std::cout<<" "<<z;std::cout<<" total="<<total<<"\n";}
  std::cout<<"CACHE builds="<<t1.builds+f1.builds+f2.builds<<" updates="<<t1.updates+f1.updates+f2.updates<<" retries="<<t1.retries+f1.retries+f2.retries<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}
