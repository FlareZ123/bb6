#pragma once
#include "needle-modular.hpp"
#include <cstdint>
#include <span>

namespace needle_window {
using namespace needle_modular;
using W=__uint128_t;
struct Term { U e; int64_t c; Cache* cache; };

// Return the exact low 128 bits of floor(z / 2^offset), for z>=0.
// The window touches at most three GMP limbs and allocates no large integers.
static W window(const Z& z,U offset) {
  static_assert(GMP_NUMB_BITS==64, "64-bit GMP limbs required");
  auto p=mpz_limbs_read(z.get_mpz_t());
  U n=mpz_size(z.get_mpz_t()), i=offset/64, s=offset%64;
  if(i>=n)return 0;
  W x=p[i];
  if(i+1<n)x|=W(p[i+1])<<64;
  if(!s)return x;
  x>>=s;
  if(i+2<n)x|=W(p[i+2])<<(128-s);
  return x;
}

// A base-2^m digit of 3^q * 2^s, restricted to its low 128 bits.
static W digit(const Z& z,U i,U m,U s) {
  W start=W(i)*m;
  if(start>=s)return window(z,U(start-s));
  U shift=U(s-start);
  return shift>=128?0:window(z,0)<<shift;
}

// If the input is divisible by D=2^m+3, its one-pass signed digit
// fold F is D*t, with |t|<B=sum_i |c_i| sum_{j<digits_i}3^j.
// Thus the low 128 bits of F must be within 3B of zero modulo 2^128.
// A failed window test is inconclusive; a true return is an exact rejection.
// The q cap bounds cache memory; the 96-bit cap bounds every intermediate
// absolute coefficient budget strictly below 2^128/3.
static bool rejects(U m,std::span<const Term> terms,U qcap=50000000) {
  if(m<128)return false;
  constexpr W cap=W(1)<<96;
  W B=0;
  for(const auto& t:terms){
    if(!t.c)continue;
    U q=t.e/m,s=t.e%m;
    if(q>qcap)return false;
    W bitsMax=(8*W(q)+4)/5+1;
    W n=(bitsMax+s+m-1)/m;
    if(n>60)return false;
    W sum=0,p=1;
    for(U i=0;i<n;i++){sum+=p;p*=3;}
    W c=t.c<0?W(0)-W(t.c):W(t.c);
    if(c>cap/sum)return false;
    B+=c*sum;
    if(B>=cap)return false;
  }
  if(B==0)return false;
  W F=0;
  for(const auto& t:terms){
    if(!t.c)continue;
    U q=t.e/m,s=t.e%m;
    const Z& z=t.cache->get(q);
    U n=U((W(bits(z))+s+m-1)/m);
    W f=0;
    for(U i=n;i-->0;)f=digit(z,i,m,s)-3*f;
    W c=W(t.c);
    F+=q%2?W(0)-c*f:c*f;
  }
  W bound=3*B;
  return F>=bound && W(0)-F>=bound;
}
} // namespace needle_window
