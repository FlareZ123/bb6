#include "needle-block-window.hpp"
#include <iostream>
#include <random>
using namespace needle_block_window;
int main(){
  std::mt19937_64 rng(0x46bb6);
  Powers p(512);BlockCache c0(p),c1(p),c2(p),c3(p),c4(p),c5(p);BlockCache* c[]={&c0,&c1,&c2,&c3,&c4,&c5};
  U amb=0,windows=0,rej=0,hits=0;
  for(U q0=0;q0<50000;q0+=137){
    U q=q0+rng()%137;Z z;mpz_ui_pow_ui(z.get_mpz_t(),3,q);
    for(U j=0;j<40;j++){
      U off=rng()%(bits(z)+1024);auto x=c[0]->get(q,off);
      if(x){assert(*x==window(z,off));windows++;}else amb++;
    }
  }
  for(U iter=0;iter<50000;iter++){
    U m=128+rng()%2000,n=1+rng()%3;std::vector<Term> terms;
    bool forced=iter%4==0;
    for(U j=0;j<n;j++){
      U e=rng()%(m*m*10);int64_t a=int64_t(rng()%(1ULL<<40))-int64_t(1ULL<<39);
      if(forced){terms.push_back({e+m,a,c[2*j]});terms.push_back({e,3*a,c[2*j+1]});}
      else terms.push_back({e,a,c[j]});
    }
    Z D=pow2(m)+3,S=0,z,two=2;
    for(auto t:terms){mpz_powm_ui(z.get_mpz_t(),two.get_mpz_t(),t.e,D.get_mpz_t());S+=Z(long(t.c))*z;}
    bool exact=mpz_divisible_p(S.get_mpz_t(),D.get_mpz_t()),r=rejects(m,terms);
    assert(!r||!exact);assert(!forced||exact);rej+=r;hits+=exact;
  }
  std::cout<<"exact windows="<<windows<<" ambiguous="<<amb<<" tests=50000 hits="<<hits<<" rejected="<<rej<<" false_rejections=0\n";
}
