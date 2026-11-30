#include "dyadic-quotient.hpp"
#include "weighted-digits.hpp"
#include "needle-jacobi.hpp"
#include "../agent20-needle-coprime/needle-modular.hpp"
#include <iostream>
#include <random>
#include <chrono>
#include <array>
#include <cstdlib>
#include <gmp.h>
namespace ns=needle_sparse;
namespace nm=needle_modular;
using U=unsigned long; using Z=mpz_class;
constexpr U r=14,N=22876792454961UL,a=11438396227483UL,n=320275094369524UL,E=n+a;
constexpr U ct=25309118,cf=23614017;
static Z randomz(gmp_randclass& rng,U bits) {
  Z z=rng.get_z_bits(bits); if(rng.get_z_bits(1)==1) z=-z; return z;
}
static void selftest(){
  gmp_randclass rng(gmp_randinit_mt);rng.seed(142846);
  U hits=0, low=0;
  for(U i=0;i<24000;i++){
    U m=1+(i*97)%521; Z B=ns::pow2(m),D=B+3;
    std::vector<dyadic::Term> ts;
    for(U j=0;j<2+i%4;j++) ts.push_back({(i*31+j*47)%m,randomz(rng,m)});
    Z S=0;for(const auto&t:ts) S+=t.c<<t.s;
    if(i%3==0 && m>=8){
      Z c=-S%D;nm::fold(c,m);ts.push_back({0,c});S+=c;
    }
    bool expected=mpz_divisible_p(S.get_mpz_t(),D.get_mpz_t());
    auto verdict=dyadic::test(m,ts);
    assert(expected==(verdict==dyadic::Verdict::divisible));
    hits+=expected;low+=(verdict==dyadic::Verdict::low_reject);
  }
  std::cout<<"SELFTEST cases=24000 hits="<<hits<<" low_reject="<<low<<"\n";
}
static Z coeff(U e,U m,nm::Cache& cache){
  return nm::red(e-e%m,m,Z(0),cache);
}
static bool positive_terminal(U m,const Z&C){
  return ns::sign({{n,1},{0,C-9},{m,-3}})>=0;
}
static bool positive_feeder(U m,const Z&C){
  auto ts=ns::numerator(r,a,0,C);ts.push_back({m,-3});ts.push_back({0,-9});
  return ns::sign(std::move(ts))>=0;
}
static bool exact(U m,bool feeder){
  Z D=ns::pow2(m)+3,C=5-2*Z(m),F;
  if(feeder){
    Z A=ns::powm(Z(2),a,D),P=0,Nine=1;
    for(U i=0;i<r;i++){P=(A*A*P+Nine*(A-3))%D;Nine*=9;}
    F=A*P+C;
  }else F=ns::powm(Z(2),n,D)+C;
  return mpz_divisible_p(F.get_mpz_t(),D.get_mpz_t()) &&
      (feeder?positive_feeder(m,C):positive_terminal(m,C));
}
static bool rotation(U m,bool feeder){
  long C=5-2*long(m);
  if(!feeder){
    U q=n/m,s=n%m,H=nm::bitsu(U(std::abs(C)));
    if((8*q+4)/5+s<m && H<m){
      if(s || (q%2==0&&C>0) || (q%2==1&&C<0)) return true;
      Z v=std::abs(C),three=3,unit;
      U ord=mpz_remove(unit.get_mpz_t(),v.get_mpz_t(),three.get_mpz_t());
      if(ord!=q || unit!=1) return true;
    }
    return s&&(8*(q+1)+4)/5<m&&H+m-s<m;
  }
  long delta=C-long(N);
  if(!delta||!C)return false;
  U s1=E%m,s2=(a+__builtin_ctzl(U(std::abs(delta))))%m;
  if(s1==s2||!s1||!s2)return false;
  U HC=nm::bitsu(3*U(std::abs(C))),HD=nm::bitsu(U(std::abs(delta)));
  if(a/m<HC)return false;
  auto good=[&](U h,U e,U H){U q=(e+h)/m,s=(e+h)%m;return s+H+8*((q+4)/5)+2<m;};
  for(U h:{U(0),(m-E%m)%m,(m-a%m)%m})
    if(good(h,E,1)&&good(h,a,HD)&&good(h,0,HC))return true;
  return false;
}
// Fast path for the raw-power-cache regime. The original pinned r14 scan
// predates this change; its logged counts remain unchanged.
static bool raw_word_reject(U m,bool feeder,nm::Cache&c1,nm::Cache&c2){
  U e=feeder?E:n,k=e/m,s=e%m;
  if(m<25000 || k>50000000 || k>64*m)return false;
  long C=5-2*long(m);
  dyadic::WeightedDigits w(m);
  if(!w.add_signed(c1.get(k),s,1,k))return false;
  if(feeder){
    U j=a/m;
    if(!w.add_signed(c2.get(j),a%m,C-long(N),j))return false;
    if(!w.add_signed(Z(1),0,3*C,0))return false;
  }else if(!w.add_signed(Z(1),0,C,0))return false;
  return w.rejected();
}
static dyadic::Verdict sparse(U m,bool feeder,nm::Cache&c1,nm::Cache&c2){
  if(raw_word_reject(m,feeder,c1,c2))return dyadic::Verdict::low_reject;
  Z C=5-2*Z(m);
  if(!feeder) {
    Z p=coeff(n,m,c1);nm::fold(p,m);nm::fold(C,m);
    return dyadic::test(m,{{n%m,p},{0,C}});
  }
  Z p=coeff(E,m,c1),q=coeff(a,m,c2)*(C-Z(N));
  C*=3;nm::fold(p,m);nm::fold(q,m);nm::fold(C,m);
  return dyadic::test(m,{{E%m,p},{a%m,q},{0,C}});
}
int main(int argc,char**argv){
  if(argc==2&&std::string(argv[1])=="--selftest"){selftest();return 0;}
  if(argc!=4){std::cerr<<"usage: scan LO HI PRIME_LIMIT\n";return 2;}
  U lo=std::stoul(argv[1]),hi=std::stoul(argv[2]),lim=std::stoul(argv[3]);
  assert(lo>=1&&lo<=hi&&hi<=ct&&lim>=5&&lim<=10000000);
  auto start=std::chrono::steady_clock::now();
  std::vector<unsigned char> mark(hi-lo+1);
  std::vector<uint32_t> spf(lim+1);
  for(U p=2;p<=lim;p++)if(!spf[p]){
    spf[p]=p;
    if(p<=lim/p)for(U j=p*p;j<=lim;j+=p)if(!spf[j])spf[j]=p;
  }
  for(U p=5;p<=lim;p++)if(spf[p]==p){
    auto [period,sol]=nm::order_log(p,spf);
    if(sol==period)continue;
    U t=nm::powmod(2,n,p),f=nm::apmod(r,a,p);
    U first=lo+(sol+period-lo%period)%period;
    for(U m=first;m<=hi;m+=period){
      U C=(5+p-2*(m%p)%p)%p;
      if((t+C)%p)mark[m-lo]|=1;
      if((f+C)%p)mark[m-lo]|=2;
    }
  }
  std::array<std::array<U,7>,2> counts{};
  nm::Cache t1,t2,f1,f2;
  for(U m=lo;m<=hi;m++){
    for(unsigned j=0;j<2;j++){
      if(j&&m>cf)continue;
      auto &c=counts[j];bool feeder=j!=0;
      if(mark[m-lo]&(1<<j)){c[0]++;continue;}
      if(m>=64&&rotation(m,feeder)){c[1]++;continue;}
      if(!feeder&&!needle_jacobi::terminal_maybe(n,m)){c[6]++;continue;}
      if(m>=64){
        auto v=feeder?sparse(m,true,f1,f2):sparse(m,false,t1,t2);
        if(v==dyadic::Verdict::low_reject){c[2]++;continue;}
        if(v==dyadic::Verdict::equality_reject){c[3]++;continue;}
      }
      if(exact(m,feeder)){c[5]++;std::cout<<"PARENT "<<(feeder?"feeder":"terminal")<<" "<<m<<"\n";}
      else c[4]++;
    }
  }
  for(unsigned j=0;j<2;j++){
    auto &c=counts[j];U total=0;for(U v:c)total+=v;
    U end=j?std::min(hi,cf):hi;
    assert(total==(end>=lo?end-lo+1:0));
    std::cout<<"COUNTS_V2 "<<(j?"feeder":"terminal")<<" "<<lo<<" "<<end;
    for(U v:c)std::cout<<" "<<v;
    std::cout<<" total="<<total<<"\n";
  }
  if(lo==1){
    Z C=5-2*Z(a);
    assert(ns::divisible({{n,1},{0,C}},a,Z(1))&&positive_terminal(a,C));
    std::cout<<"EXCEPTION terminal "<<a<<"\n";
  }
  std::cout<<"SECONDS "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}
