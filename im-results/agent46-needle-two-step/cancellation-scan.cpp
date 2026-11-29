#include "needle-block-window.hpp"
#include <array>
#include <chrono>
#include <iostream>
#include <omp.h>
using namespace needle_modular;
using W=__uint128_t;
static W log3ceil(U k){return (8*W(k)+4)/5;}
static U ordinary(U n,U H){
  U lo=0,hi=n-1;
  while(lo<hi){U m=lo+(hi-lo)/2+1; if(W(m)<W(H)+2*W(n/m)+2)lo=m;else hi=m-1;}
  return lo;
}
static bool terminal_rotation(U n,U m,int64_t c){
  U q=n/m,s=n%m,H=bitsu(U(std::abs(c)));
  if(log3ceil(q)+s<m&&H<m){
    if(s)return true;
    if((q%2==0&&c>0)||(q%2==1&&c<0))return true;
    U a=U(std::abs(c)),v=0;while(a%3==0){a/=3;v++;}
    if(v!=q||a!=1)return true;
  }
  if(s&&log3ceil(q+1)<m&&W(H)+m-s<m)return true;
  return false;
}
static bool feeder_rotation(U r,U N,U a,U E,U m,int64_t C){
  if(2*W(m)>a)return false;
  U u=U(std::abs(C)),v=0;while(u%3==0){u/=3;v++;}
  if(v>=2*r+a/m-1)return false;
  U H2=bitsu(U(std::abs(C-int64_t(N)))),H3=bitsu(U(std::abs(3*C)));
  auto good=[&](U h,U e,U H){U q=(e+h)/m,s=(e+h)%m;return W(s)+H+8*W((q+4)/5)+2<m;};
  for(U h:{U(0),(m-E%m)%m,(m-a%m)%m})
    if(good(h,E,1)&&good(h,a,H2)&&good(h,0,H3))return true;
  return false;
}
static U modui(const Z& z,U p){return mpz_fdiv_ui(z.get_mpz_t(),p);}
static bool exact_feeder(U r,U a,U m,U M,int64_t C,const Z& D){
  Z A,two=2,P=0,n=1;mpz_powm_ui(A.get_mpz_t(),two.get_mpz_t(),a,D.get_mpz_t());
  for(U i=0;i<r;i++){P=(A*A*P+n*(A-3))%D;n*=9;}
  Z F=A*P+long(C);if(!mpz_divisible_p(F.get_mpz_t(),D.get_mpz_t()))return false;
  assert(bits(3*D+Z(std::abs(C)))<M-1);return true;
}
int main(int argc,char**argv){
  if(argc!=8){std::cerr<<"usage: cancellation-scan r terminal|feeder|both lo hi prime-limit window-qcap block-stride\n";return 2;}
  U r=std::stoul(argv[1]),lo=std::stoul(argv[3]),hi=std::stoul(argv[4]),limit=std::stoul(argv[5]),qcap=std::stoul(argv[6]);
  U stride=std::stoul(argv[7]);
  assert(r>=8&&r<=15&&lo>=1&&limit>=7&&limit<=10000000);
  std::string mode=argv[2];bool terminal=mode!="feeder",feeder=mode!="terminal";assert(mode=="terminal"||mode=="feeder"||mode=="both");
  U N=1;for(U i=0;i<r;i++)N*=9;U a=(N+5)/2,M=2*r*a,E=M+a,K=M-1;
  U H=bitsu(2*K+5),cutT=ordinary(M,H);
  Z square=(Z(13)*(r+1)*a-1)/4;mpz_sqrt(square.get_mpz_t(),square.get_mpz_t());U cutF=square.get_ui();
  if(hi==0)hi=std::max(terminal?cutT:0,feeder?cutF:0);
  assert(lo<=hi&&hi<=std::max(terminal?cutT:0,feeder?cutF:0));
  auto start=std::chrono::steady_clock::now();auto elapsed=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
  std::cout<<"r="<<r<<" N="<<N<<" a="<<a<<" K="<<K<<" terminalCut="<<cutT<<" feederCut="<<cutF<<" lo="<<lo<<" hi="<<hi<<" primeLimit="<<limit<<" qcap="<<qcap<<std::endl;
  std::vector<uint32_t> spf(limit+1);std::vector<U> primes;
  for(U p=2;p<=limit;p++)if(!spf[p]){spf[p]=p;primes.push_back(p);if(p<=limit/p)for(U k=p*p;k<=limit;k+=p)if(!spf[k])spf[k]=p;}
  std::vector<uint8_t> flags(hi-lo+1,0);
  U totalT=0,totalF=0;
  for(U m=lo;m<=hi;m++){if(!terminal||m>cutT)flags[m-lo]|=1;else totalT++;if(!feeder||m>cutF)flags[m-lo]|=2;else totalF++;}
  U primeT=0,primeF=0;
  for(U p:primes){if(p<5)continue;auto [period,res]=order_log(p,spf);if(res==period)continue;
    U m0=res?res:period;if(m0<lo)m0+=((lo-m0+period-1)/period)*period;
    if(m0>hi)continue;
    U pt=terminal?powmod(2,M,p):0,pf=feeder?apmod(r,a,p):0;
    for(U m=m0;m<=hi;m+=period){auto& f=flags[m-lo];U v=(5+p-2*(m%p)%p)%p;
      if(!(f&1)&&(pt+v)%p){f|=1;primeT++;}
      if(!(f&2)&&(pf+v)%p){f|=2;primeF++;}
    }
  }
  std::cout<<"prime terminal="<<primeT<<"/"<<totalT<<" feeder="<<primeF<<"/"<<totalF<<" seconds="<<elapsed()<<std::endl;
  U rotT=0,rotF=0,winT=0,winF=0,sparseT=0,sparseF=0,fullT=0,fullF=0;
  std::vector<U> parentsT,parentsF;
  needle_block_window::Powers powers(stride?stride:1);
  #pragma omp parallel reduction(+:rotT,rotF,winT,winF,sparseT,sparseF,fullT,fullF)
  {
    Cache ct,ce,ca,cc;
    needle_block_window::BlockCache bt(powers),be(powers),ba(powers),bc(powers);
    #pragma omp for schedule(static)
    for(U m=lo;m<=hi;m++){
      auto f=flags[m-lo];if(f==3)continue;
      int64_t C=5-2*int64_t(m);
      if(!(f&1)&&terminal_rotation(M,m,C)){f|=1;rotT++;}
      if(!(f&2)&&feeder_rotation(r,N,a,E,m,C)){f|=2;rotF++;}
      if(!(f&1)&&qcap){
        bool reject=false;
        if(stride){std::array<needle_block_window::Term,2> t{{{M,1,&bt},{0,C,&bc}}};reject=needle_block_window::rejects(m,t,qcap);}
        else{std::array<needle_window::Term,2> t{{{M,1,&ct},{0,C,&cc}}};reject=needle_window::rejects(m,t,qcap);}
        if(reject){f|=1;winT++;}
      }
      if(!(f&2)&&qcap){
        bool reject=false;
        if(stride){std::array<needle_block_window::Term,3> t{{{E,1,&be},{a,C-int64_t(N),&ba},{0,3*C,&bc}}};reject=needle_block_window::rejects(m,t,qcap);}
        else{std::array<needle_window::Term,3> t{{{E,1,&ce},{a,C-int64_t(N),&ca},{0,3*C,&cc}}};reject=needle_window::rejects(m,t,qcap);}
        if(reject){f|=2;winF++;}
      }
      if(f==3)continue;
      Z D=pow2(m)+3;
      if(!(f&1)){
        Z S=red(M,m,D,ct)+long(C);bool hit=divisible(S,m,D);
        if(m%997==0||hit)assert(hit==bool(mpz_divisible_p(S.get_mpz_t(),D.get_mpz_t())));
        if(!hit)sparseT++;else{fullT++;assert(m<K-2);
          #pragma omp critical
          {parentsT.push_back(m);std::cerr<<"TERMINAL_PARENT "<<m<<std::endl;}
        }
      }
      if(!(f&2)){
        Z S=red(E,m,D,ce)+long(C-int64_t(N))*red(a,m,D,ca)+3*long(C);bool hit=divisible(S,m,D);
        if(m%997==0||hit)assert(hit==bool(mpz_divisible_p(S.get_mpz_t(),D.get_mpz_t())));
        if(!hit)sparseF++;else{fullF++;if(exact_feeder(r,a,m,M,C,D)){
          #pragma omp critical
          {parentsF.push_back(m);std::cerr<<"FEEDER_PARENT "<<m<<std::endl;}
        }}
      }
    }
  }
  assert(primeT+rotT+winT+sparseT+fullT==totalT);assert(primeF+rotF+winF+sparseF+fullF==totalF);
  std::sort(parentsT.begin(),parentsT.end());std::sort(parentsF.begin(),parentsF.end());
  std::cout<<"TERMINAL total="<<totalT<<" prime="<<primeT<<" rotation="<<rotT<<" window="<<winT<<" dense="<<sparseT<<" exact="<<fullT<<" parents_m=";for(U m:parentsT)std::cout<<m<<",";std::cout<<"\n";
  std::cout<<"FEEDER total="<<totalF<<" prime="<<primeF<<" rotation="<<rotF<<" window="<<winF<<" dense="<<sparseF<<" exact="<<fullF<<" parents_m=";for(U m:parentsF)std::cout<<m<<",";std::cout<<"\nseconds="<<elapsed()<<std::endl;
}
