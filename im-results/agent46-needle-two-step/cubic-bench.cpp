#include "cubic.hpp"
#include <iostream>
#include <chrono>
#include <cstdlib>
#include <gmpxx.h>
int main(int argc,char**argv){
 uint64_t l=argc>1?std::strtoull(argv[1],nullptr,10):10001,r=argc>2?std::strtoull(argv[2],nullptr,10):1010000;
 uint64_t n=3088366981419810ULL;uint64_t T=0,B=0,Tj=0,Bj=0,Tjc=0,Bjc=0;
 mpz_class C,D; auto t=std::chrono::steady_clock::now();
 for(uint64_t m=l;m<=r;++m){
   int64_t c1=5-2*int64_t(m),c2=47-22*int64_t(m);
   bool t=needle_cubic::maybe(m,n,c1),b=needle_cubic::maybe(m,n+3,c2);T+=!t;B+=!b;
   if(m>=24){
     uint64_t u=-c1, v=-c2;mpz_class U=u,V=v;
     D=(needle_cubic::pow2mod(m,u)+3)%u;int tj=mpz_jacobi(D.get_mpz_t(),U.get_mpz_t())*(u%4==3?-1:1);
     D=(needle_cubic::pow2mod(m,v)+3)%v;int bj=mpz_jacobi(D.get_mpz_t(),V.get_mpz_t())*(v%4==3?-1:1);
     Tj+=(tj!=1);Bj+=(bj!=-1);Tjc+=(tj==1&&!t);Bjc+=(bj==-1&&!b);
   }
 }
 std::cout<<l<<","<<r<<" T cubic reject="<<T<<" T jacobi reject="<<Tj<<" T additional cubic="<<Tjc<<" B cubic reject="<<B<<" B jacobi reject="<<Bj<<" B additional cubic="<<Bjc<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<"\n";
}
