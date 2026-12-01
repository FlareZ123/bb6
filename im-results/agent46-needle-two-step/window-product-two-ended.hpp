#pragma once
#include <gmpxx.h>
#include <cassert>
#include <cstdint>
#include <algorithm>
#include <limits>
#include <vector>

namespace needle_window2 {
using U=unsigned long; using Z=mpz_class;
inline U bits(const Z& x){return x==0 ? 0 : mpz_sizeinbase(x.get_mpz_t(),2);}
inline Z power3(U e){Z z;mpz_ui_pow_ui(z.get_mpz_t(),3,e);return z;}
inline Z pow2(U e){Z z=1;mpz_mul_2exp(z.get_mpz_t(),z.get_mpz_t(),e);return z;}
inline void mod2(Z& x,U w){mpz_fdiv_r_2exp(x.get_mpz_t(),x.get_mpz_t(),w);}
inline void shiftRight(Z& x,U w){mpz_fdiv_q_2exp(x.get_mpz_t(),x.get_mpz_t(),w);}
// Return floor(x/2^off) modulo 2^width, reading only the intersecting limbs.
inline Z window(const Z& x,U off,U width){
  assert(x>=0); U b=bits(x); if(!width||off>=b)return 0;
  width=std::min(width,b-off); const U B=GMP_NUMB_BITS;
  U n=(width+B-1)/B, k=off/B, s=off%B, sz=mpz_size(x.get_mpz_t());
  const mp_limb_t* src=mpz_limbs_read(x.get_mpz_t()); Z z;
  mp_limb_t* dst=mpz_limbs_write(z.get_mpz_t(),n);
  for(U i=0;i<n;++i){
    mp_limb_t v=k+i<sz?src[k+i]>>s:0;
    if(s&&k+i+1<sz)v|=(src[k+i+1]<<(B-s))&GMP_NUMB_MASK;
    dst[i]=v&GMP_NUMB_MASK;
  }
  if(width%B)dst[n-1]&=(mp_limb_t(1)<<(width%B))-1;
  mpz_limbs_finish(z.get_mpz_t(),n);return z;
}
// Exact product window with bounded carry from the discarded low bits.
// A rare ambiguous carry is handled by increasing guard bits; no approximation.
inline Z product_window(const Z& p,const Z& f,U off,U width,U* retries=nullptr){
  assert(p>=0&&f>=0); if(!width||!p||!f)return 0;
  if(f==1)return window(p,off,width);
  U fb=bits(f),guard=16;
  while(true){
    U h=std::min(off,fb+guard),cut=off-h;
    Z hval=window(p,cut,h+width),low=hval*f;
    if(cut){
      Z hi=low+f-1;shiftRight(hi,h);shiftRight(low,h);
      if(hi!=low){if(retries)++*retries;guard=std::min(off,guard*2);continue;}
    }else shiftRight(low,h);
    mod2(low,width);return low;
  }
}
// Anchor cache for ascending exponents, i.e. descending denominator indices.
// Anchor power is materialized once per stride, not for each candidate.
struct Cache {
  U stride, anchor=0; Z p=1, stridePower;
  U builds=0,updates=0,retries=0;
  explicit Cache(U s=4096):stride(s),stridePower(power3(s)){assert(s);}
  void prepare(U q){
    U a=q-q%stride;
    if(a==anchor)return;
    if(a>anchor&&a-anchor<=stride*4){
      if(a-anchor==stride)p*=stridePower;else p*=power3(a-anchor);
      ++updates;
    }else {p=power3(a);++builds;}
    anchor=a;
  }
  Z factor(U q){prepare(q);return power3(q-anchor);}
};
// A reduced term c*(-3)^q*2^s. Cached p=3^(q-q%stride), f=3^(q%stride).
struct Input { U q,s; Z c; Cache* cache; };
struct Prepared { const Z* p; Z f,c; U digits,s; Cache* cache; };
enum class Verdict { inconclusive, reject, highReject, maybe };
// Exact necessary condition only; MAYBE must undergo independent exact check.
inline Verdict test(U m,const std::vector<Input>& inputs){
  assert(m>0); std::vector<Prepared> ts; Z W=0;
  for(const auto&t:inputs){
    assert(t.s<m);if(!t.c)continue;
    // Inputs with distinct nonzero q must have distinct caches.
    assert(t.cache);
    for(const auto& old:ts)assert(old.cache!=t.cache);
    auto f=t.cache->factor(t.q);
    U digits=1+(bits(t.cache->p)+bits(f)-1)/m;
    // Conservative upper bit length; a possible extra top digit is zero.
    Z c=(t.q&1)?-t.c:t.c;
    W+=abs(c)*((power3(digits)-1)/2);
    ts.push_back({&t.cache->p,std::move(f),std::move(c),digits,t.s,t.cache});
  }
  if(!W)return Verdict::maybe;
  U w=bits(W)+64; if(w>m)return Verdict::inconclusive;
  Z S=0,Q=0;
  for(auto&t:ts){
    Z sr=0,qr=0;
    for(U i=t.digits;i-->0;){
      sr*=-3;qr*=-3;
      if(t.s<w){Z d=product_window(*t.p,t.f,i*m,w-t.s,&t.cache->retries);d<<=t.s;sr+=d;}
      if(t.s){Z d=product_window(*t.p,t.f,i*m+m-t.s,std::min(w,t.s),&t.cache->retries);qr+=d;}
      mod2(sr,w);mod2(qr,w);
    }
    S+=t.c*sr;Q+=t.c*qr;mod2(S,w);mod2(Q,w);
  }
  Z M=pow2(w),inv=(pow2(w+(w%2==0))+1)/3;
  Z delta=S*inv-Q;mod2(delta,w);
  Z bound=3*W;
  if(delta>bound && M-delta>bound)return Verdict::reject;
  // Unique correction k-Q in [-3W,3W]. Test the opposite (high) end.
  if(delta>bound)delta-=M;
  Z J=0;
  for(auto&t:ts){Z jr=0,jq=0;for(U i=t.digits;i-->0;){jr*=-3;jq*=-3;
    if(t.s>=m-w){Z d=product_window(*t.p,t.f,i*m,m-t.s,&t.cache->retries);d<<=t.s-(m-w);jr+=d;}
    else jr+=product_window(*t.p,t.f,i*m+m-w-t.s,w,&t.cache->retries);
    if(t.s>m-w){U off=2*m-w-t.s;jq+=product_window(*t.p,t.f,i*m+off,m-off,&t.cache->retries);}
  }J+=t.c*(jr-3*jq);}
  if(abs(delta*M-J)>13*W)return Verdict::highReject;
  return Verdict::maybe;
}
} // namespace needle_window2
