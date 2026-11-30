#pragma once
#include "dyadic-quotient.hpp"
#include <limits>

namespace dyadic {
// A low-word test that does not copy or fold the full m-bit coefficient.
// Given raw 3^q, evaluate its base-B digits at -3, B=2^m.
// For digit d_i and weight w_i, use Q_i=w_i*floor(d_i*2^s/B).
// W=sum |w_i|; |S-QB|<WB, 2|S|<WB^2. If D=B+3 divides S,
// |S/D-Q|<3W and the low word fixes its residue modulo 2^64.
// A false return (from add or rejected) is inconclusive, never a witness.
struct WeightedDigits {
  static constexpr uint64_t limit=UINT64_MAX/6;
  uint64_t sm=0,qm=0,W=0;
  bool valid=true;
  U m;
  explicit WeightedDigits(U width):m(width){assert(m>=64);}
  bool add(const Z& raw,U shift,uint64_t magnitude,bool negative){
    assert(raw>=0 && shift<m);
    if(!valid)return false;
    if(raw==0 || magnitude==0)return true;
    U bits=mpz_sizeinbase(raw.get_mpz_t(),2);
    U digits=1+(bits-1)/m;
    for(U i=0;i<digits;i++){
      if(magnitude>limit-W){valid=false;return false;}
      W+=magnitude;
      uint64_t w=negative?uint64_t(0)-magnitude:magnitude;
      U off=i*m;
      if(shift<64)sm+=w*(slice(raw,off)<<shift);
      if(shift){
        uint64_t h=slice(raw,off+m-shift);
        if(shift<64)h&=(UINT64_C(1)<<shift)-1;
        qm+=w*h;
      }
      if(i+1<digits){
        if(magnitude>limit/3){valid=false;return false;}
        magnitude*=3;
        negative=!negative;
      }
    }
    return true;
  }
  bool add_signed(const Z& raw,U shift,long multiplier,U exponent){
    uint64_t u=uint64_t(multiplier);
    uint64_t mag=multiplier<0?uint64_t(0)-u:u;
    return add(raw,shift,mag,(multiplier<0) != bool(exponent&1));
  }
  bool rejected() const{
    if(!valid||!W)return false;
    uint64_t d=sm*UINT64_C(0xAAAAAAAAAAAAAAAB)-qm,b=3*W;
    return d>b && uint64_t(0)-d>b;
  }
};
} // namespace dyadic
