#pragma once
#include <cstdint>
#include <cassert>
namespace needle_jacobi {
using U=uint64_t;
using Wide=__uint128_t;
inline U mulmod(U a,U b,U m){return U(Wide(a)*b%m);}
inline U powmod(U a,U e,U m){assert(m); U v=1%m;a%=m;while(e){if(e&1)v=mulmod(v,a,m);a=mulmod(a,a,m);e>>=1;}return v;}
inline int jacobi(U a,U n){
  assert(n&&(n&1));a%=n;int sign=1;
  while(a){
    while(!(a&1)){a>>=1;if((n&7)==3||(n&7)==5)sign=-sign;}
    if((a&3)==3&&(n&3)==3)sign=-sign;
    U t=n%a;n=a;a=t;
  }
  return n==1?sign:0;
}
// Necessary for (2^m+3)|(2^n+5-2m), m>=3.
// For m<3 leave the candidate unfiltered; for oversized m avoid overflow.
inline bool terminal_maybe(U n,U m){
  if(m<3||m>UINT64_MAX/2)return true;
  U u=2*m-5;
  U x=U((Wide(powmod(2,m,u))+3)%u);
  int j=jacobi(x,u);
  if((m-3)&1)j=-j;
  return j==((n&1)?-1:1);
}
}
