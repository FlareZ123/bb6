#include "weighted-digits.hpp"
#include <iostream>
#include <random>
#include <chrono>
using dyadic::U;using dyadic::Z;
int main(){
  gmp_randclass g(gmp_randinit_mt);g.seed(148230912);
  std::mt19937_64 rng(148230912);
  U rejected=0,divisible=0,inconclusive=0;
  for(U j=0;j<24000;j++){
    U m=64+rng()%129;Z B=1;B<<=m;Z D=B+3,S=0;
    dyadic::WeightedDigits a(m);
    for(U i=0;i<2+j%4;i++){
      U q=rng()%500,s=rng()%m;
      long k=long(rng()%10000000000000UL);
      if(rng()&1)k=-k;
      Z z;mpz_ui_pow_ui(z.get_mpz_t(),3,q);
      a.add_signed(z,s,k,q);
      Z t=z*k;t<<=s;if(q&1)t=-t;S+=t;
    }
    if(j%3==0){
      Z c=-S%D,mag=abs(c);
      a.add(mag,0,1,c<0);S+=c;
    }
    bool yes=mpz_divisible_p(S.get_mpz_t(),D.get_mpz_t());
    bool no=a.rejected();
    assert(!(yes&&no));
    rejected+=no;divisible+=yes;inconclusive+=!no&&!yes;
  }
  std::cout<<"WEIGHTED_TEST cases=24000 divisible="<<divisible<<" rejected="<<rejected<<" inconclusive="<<inconclusive<<"\n";
  // Compare no-copy to original folded coefficient screen on a larger
  // digit-width domain, including forced exact cancellation.
  U both=0,rawNo=0,foldNo=0;
  for(U j=0;j<1000;j++){
    U m=2000+rng()%8001,s=rng()%m,q=rng()%(m*5);
    Z B=1;B<<=m;Z D=B+3,z;mpz_ui_pow_ui(z.get_mpz_t(),3,q);
    Z c=z;if(q&1)c=-c;
    Z S=c<<s,tail=long(rng()%1000000);
    if(j%5==0)tail=-S%D;
    S+=tail;
    dyadic::WeightedDigits a(m);
    a.add_signed(z,s,1,q);
    a.add(abs(tail),0,1,tail<0);
    bool no=a.rejected();
    assert(!(no&&mpz_divisible_p(S.get_mpz_t(),D.get_mpz_t())));
    rawNo+=no;
    Z folded=c%D;if(folded>=B)folded-=D;if(folded<=-B)folded+=D;
    Z t=tail%D;if(t>=B)t-=D;if(t<=-B)t+=D;
    bool f=dyadic::test(m,{{s,folded},{0,t}})!=dyadic::Verdict::divisible;
    foldNo+=f;both+=no&&f;
    assert(!no||f);
  }
  std::cout<<"WEIGHTED_COMPARE cases=1000 raw_rejected="<<rawNo<<" folded_rejected="<<foldNo<<" both="<<both<<"\n";
}
