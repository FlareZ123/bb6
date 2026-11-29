#pragma once
#include "needle-window.hpp"
#include <optional>

namespace needle_block_window {
using namespace needle_modular;
using needle_window::W;
using needle_window::window;

// Extract exactly length low bits of floor(z/2^offset), without copying
// the limbs outside that interval. z is nonnegative.
static void extract(Z& out,const Z& z,U offset,U length) {
  assert(length>0);
  const mp_limb_t* src=mpz_limbs_read(z.get_mpz_t());
  U size=mpz_size(z.get_mpz_t()),i=offset/64,s=offset%64,n=(length+63)/64;
  if(i>=size){out=0;return;}
  auto dst=mpz_limbs_write(out.get_mpz_t(),n);
  for(U j=0;j<n;j++){
    U k=i+j;mp_limb_t v=k<size?src[k]>>s:0;
    if(s&&k+1<size)v|=src[k+1]<<(64-s);
    dst[j]=v;
  }
  if(length%64)dst[n-1]&=(mp_limb_t(1)<<(length%64))-1;
  mpz_limbs_finish(out.get_mpz_t(),n);
}

struct Powers {
  U stride;
  std::vector<Z> p;
  explicit Powers(U stride_):stride(stride_),p(stride+1){assert(stride>0);p[0]=1;for(U i=1;i<=stride;i++)p[i]=3*p[i-1];}
};

struct BlockCache {
  const Powers& powers;
  U base=0;
  Z anchor=1,divisor,tmp,prod,rem,quo;
  explicit BlockCache(const Powers& p):powers(p){}
  void set(U q) {
    U b=q-q%powers.stride;
    if(b==base)return;
    if(b<base&&base-b<=32*powers.stride){
      U delta=base-b;
      if(delta==powers.stride)mpz_divexact(anchor.get_mpz_t(),anchor.get_mpz_t(),powers.p.back().get_mpz_t());
      else{mpz_ui_pow_ui(divisor.get_mpz_t(),3,delta);mpz_divexact(anchor.get_mpz_t(),anchor.get_mpz_t(),divisor.get_mpz_t());}
    }else mpz_ui_pow_ui(anchor.get_mpz_t(),3,b);
    base=b;
  }
  // A short product window of 3^q = anchor * 3^(q-base). Only the anchor
  // window is extracted; a rigorous carry check deals with the omitted bits.
  std::optional<W> get(U q,U offset) {
    set(q);const Z& f=powers.p[q-base];
    if(q==base)return window(anchor,offset);
    if(!offset)return window(anchor,0)*window(f,0);
    U g=bits(f)+16,start=offset>g?offset-g:0;
    U shift=offset-start;
    extract(tmp,anchor,start,shift+128);
    prod=tmp*f;
    if(start){
      mpz_tdiv_r_2exp(rem.get_mpz_t(),prod.get_mpz_t(),shift);
      rem+=f;
      // If the discarded low part could cause a carry, return inconclusive.
      if(bits(rem)>shift)return std::nullopt;
    }
    mpz_tdiv_q_2exp(quo.get_mpz_t(),prod.get_mpz_t(),shift);
    return window(quo,0);
  }
};
struct Term { U e; int64_t c; BlockCache* cache; };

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
    // Use the upper bound on the digit count; extra leading zero digits
    // are harmless, and this avoids computing a dense power for its length.
    U n=U(((8*W(q)+4)/5+1+s+m-1)/m);
    W f=0;
    for(U i=n;i-->0;){
      W start=W(i)*m;
      std::optional<W> z;
      if(start>=s)z=t.cache->get(q,U(start-s));
      else if(s-start>=128)z=0;
      else{z=t.cache->get(q,0);if(z)*z<<=U(s-start);}
      if(!z)return false;
      f=*z-3*f;
    }
    W c=W(t.c);
    F+=q%2?W(0)-c*f:c*f;
  }
  W bound=3*B;
  return F>=bound && W(0)-F>=bound;
}
} // namespace needle_block_window
