#include "needle-window.hpp"
#include <iostream>
#include <random>
using namespace needle_window;
int main(){
  std::mt19937_64 rng(0x46b6);
  Cache c[6];
  U rejectsCount=0,hits=0,tests=0;
  for(U iter=0;iter<40000;iter++){
    U m=128+rng()%1024,n=1+rng()%3;
    std::vector<Term> terms;
    bool forced=iter%4==0;
    for(U j=0;j<n;j++){
      U e=rng()%(m*m*2),q=e/m;
      int64_t a=int64_t(rng()%(1ULL<<40))-int64_t(1ULL<<39);
      if(forced){terms.push_back({e+m,a,&c[2*j]});terms.push_back({e,3*a,&c[2*j+1]});}
      else terms.push_back({e,a,&c[j]});
    }
    Z D=pow2(m)+3,S=0,z,two=2;
    for(auto t:terms){mpz_powm_ui(z.get_mpz_t(),two.get_mpz_t(),t.e,D.get_mpz_t());S+=Z(long(t.c))*z;}
    bool exact=mpz_divisible_p(S.get_mpz_t(),D.get_mpz_t());
    bool re=needle_window::rejects(m,terms);
    assert(!re||!exact);assert(!forced||exact);
    rejectsCount+=re;hits+=exact;tests++;
  }
  for(U iter=0;iter<30000;iter++){
    U m=128+rng()%2000,n=1+rng()%3;std::vector<Term> terms;
    bool forced=iter%4==0;
    for(U j=0;j<n;j++){
      U e=rng()%(m*m*10),q=e/m;
      int64_t a=int64_t(rng()%(1ULL<<20))-int64_t(1ULL<<19);
      if(forced){terms.push_back({e+m,a,&c[2*j]});terms.push_back({e,3*a,&c[2*j+1]});}
      else terms.push_back({e,a,&c[j]});
    }
    Z D=pow2(m)+3,S=0,z,two=2;
    for(auto t:terms){mpz_powm_ui(z.get_mpz_t(),two.get_mpz_t(),t.e,D.get_mpz_t());S+=Z(long(t.c))*z;}
    bool exact=mpz_divisible_p(S.get_mpz_t(),D.get_mpz_t());
    bool re=needle_window::rejects(m,terms);
    assert(!re||!exact);assert(!forced||exact);
    rejectsCount+=re;hits+=exact;tests++;
  }
  std::cout<<"tests="<<tests<<" exact_hits="<<hits<<" window_rejections="<<rejectsCount<<" false_rejections=0\n";
}
