#pragma once
#include <gmpxx.h>
#include <cstdint>
#include <cassert>
#include <vector>
#include "../agent20-needle-coprime/needle-sparse-exact.hpp"
namespace dyadic {
using U=unsigned long; using Z=mpz_class;
struct Term { U s; Z c; };
enum class Verdict { low_reject, equality_reject, divisible };
inline uint64_t slice(const Z& z,U off) {
#if GMP_NUMB_BITS == 64
  U i=off/64,h=off%64;
  uint64_t a=mpz_getlimbn(z.get_mpz_t(),i);
  return h ? (a>>h)|(uint64_t(mpz_getlimbn(z.get_mpz_t(),i+1))<<(64-h)) : a;
#else
  Z t;
  mpz_tdiv_q_2exp(t.get_mpz_t(),z.get_mpz_t(),off);
  mpz_abs(t.get_mpz_t(),t.get_mpz_t());
  mpz_fdiv_r_2exp(t.get_mpz_t(),t.get_mpz_t(),64);
  uint64_t v=0; size_t count=0;
  mpz_export(&v,&count,1,sizeof(v),0,0,t.get_mpz_t());
  return v;
#endif
}
inline uint64_t signed_slice(const Z& z,U off) {
  uint64_t v=slice(z,off);
  return z<0 ? uint64_t(0)-v : v;
}
// Preconditions: 0<=s<m and |c|<2^m for every term.
inline Verdict test(U m,const std::vector<Term>& terms) {
  assert(m>0 && !terms.empty() && terms.size()<=16);
  for(const auto& t:terms) assert(t.s<m && (t.c==0 || mpz_sizeinbase(t.c.get_mpz_t(),2)<=m));
  if(m<64) {
    Z s=0,d=1; d<<=m; d+=3;
    for(const auto& t:terms) s+=t.c<<t.s;
    return mpz_divisible_p(s.get_mpz_t(),d.get_mpz_t()) ? Verdict::divisible : Verdict::equality_reject;
  }
  uint64_t sm=0,qm=0;
  for(const auto& t:terms) {
    if(t.s<64) sm+=signed_slice(t.c,0)<<t.s;
    qm+=signed_slice(t.c,m-t.s);
  }
  uint64_t delta=sm*UINT64_C(0xAAAAAAAAAAAAAAAB)-qm;
  uint64_t bound=3*terms.size();
  long correction;
  if(delta<=bound) correction=long(delta);
  else if(uint64_t(0)-delta<=bound) correction=-long(uint64_t(0)-delta);
  else return Verdict::low_reject;
  Z k=correction;
  for(const auto& t:terms) {
    Z q; mpz_tdiv_q_2exp(q.get_mpz_t(),t.c.get_mpz_t(),m-t.s); k+=q;
  }
  // Exact check by sparse signed carry, using original two-term helper.
  // Q is formed only if the necessary low-word condition passed.
  std::vector<std::pair<U,Z>> v;
  for(const auto& t:terms) v.emplace_back(t.s,t.c);
  v.emplace_back(m,-k); v.emplace_back(0,-3*k);
  return needle_sparse::sign(v)==0 ? Verdict::divisible : Verdict::equality_reject;
}
}
