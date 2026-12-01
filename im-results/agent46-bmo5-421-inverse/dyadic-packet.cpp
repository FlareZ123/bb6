#include <gmpxx.h>
#include <iostream>
#include <chrono>
#include <stdexcept>
#include <cstdint>
#include <string>
#include <algorithm>
#include <random>
#include <vector>
#include <utility>
using Z=mpz_class;
using U=unsigned long;
struct Orbit { U k; Z q; U direct=0,blocks=0,batched=0,exceptions=0,maxa=0; bool halted=false; };
// Exact ordinary relaxed step, followed by exact signed return on failure.
void one(Orbit &o) {
  Z T=Z(10)<<o.k, p=o.q; U a=0;
  do {p*=3; ++a;} while(p<=T-2);
  o.maxa=std::max(o.maxa,a); o.direct++;
  p+=3; p-=T;
  if(p>=o.k+7){++o.k;o.q=std::move(p);return;}
  if(!p.fits_ulong_p()||p<2)throw std::runtime_error("invalid relaxed exit");
  ++o.exceptions;
  U w=2*p.get_ui()-3,b=o.k;
  while(true){
    if(w==2*b+3){o.k=b;o.halted=true;return;}
    if(w==2*b+7){o.k=b+1;o.q=3*b+15;return;}
    if(3*w<=2*b+9){w*=3;++b;continue;}
    o.k=b+2;o.q=(3*w+3)/2;return;
  }
}
Orbit seed(int m){if(m==252)return {1,15};if(m==421)return {0,6};if(m==754)return {0,8};throw std::runtime_error("seed");}
struct Packet { U n=0; Z M=1,C=0,D=0; U maxa=0; };
struct Stats { U leaves=0,uncertain=0,joins=0,coarsens=0; } stats;
Z floor2(const Z& v,U s){Z z;mpz_fdiv_q_2exp(z.get_mpz_t(),v.get_mpz_t(),s);return z;}
Z ceil2(const Z& v,U s){Z z;mpz_cdiv_q_2exp(z.get_mpz_t(),v.get_mpz_t(),s);return z;}
// x is in [lo*2^shift,hi*2^shift]. Inclusive, so exact at shift=0.
std::pair<Z,Z> applyBounds(U k,U shift,const Z& lo,const Z& hi,const Packet& p){
  Z base=(10*p.C)<<(k-shift), c=3*p.D;
  return {p.M*lo-base+floor2(c,shift),p.M*hi-base+ceil2(c,shift)};
}
Packet combine(Packet a,Packet b){
  if(!a.n)return b;if(!b.n)return a;
  ++stats.joins;
  Packet r;
  r.n=a.n+b.n;r.maxa=std::max(a.maxa,b.maxa);
  r.C=b.M*a.C+(b.C<<a.n);r.D=b.M*a.D+b.D;r.M=a.M*b.M;
  return r;
}
bool gate(const Z& lower,U shift,U k){
  if(lower<=0)return false;
  if(shift>=8*sizeof(U))return true;
  U needed=k+7, s=U(1)<<shift;
  return lower >= needed/s+(needed%s!=0);
}
Packet leaf(U k,U shift,Z lo,Z hi,U len){
  ++stats.leaves;Packet r;Z T=Z(10)<<(k-shift),pow2=1;
  const U addlo=(shift==0?3:shift==1?1:0),addhi=(shift==0?3:shift==1?2:1);
  for(U t=0;t<len;++t){
    Z l=lo,u=hi,p=1;U a=0;
    if(l<=0){++stats.uncertain;break;}
    for(;;){l*=3;u*=3;p*=3;++a;
      if(shift==0?l>T-2:l>=T)break;
      if(shift==0?u>T-2:u>=T){++stats.uncertain;return r;}
    }
    l-=T;u-=T;l+=addlo;u+=addhi;
    if(!gate(l,shift,k+t)){++stats.uncertain;break;}
    lo=std::move(l);hi=std::move(u);
    r.M*=p;r.C=p*r.C+pow2;r.D=p*r.D+1;
    r.n++;r.maxa=std::max(r.maxa,a);pow2<<=1;T<<=1;
  }
  return r;
}
// Infer prefix with interval proof; recursive precision is proportional to local block length.
Packet infer(U k,U shift,const Z& lo,const Z& hi,U len,U base=64,U precision=3){
  if(!len)return {};
  U want=precision*len+64;
  if(k>want && k-want>shift){
    U d=k-want-shift;++stats.coarsens;
    Z l=floor2(lo,d),h=ceil2(hi,d);
    return infer(k,shift+d,l,h,len,base,precision);
  }
  if(len<=base)return leaf(k,shift,lo,hi,len);
  U half=len/2;
  Packet a=infer(k,shift,lo,hi,half,base,precision);
  if(a.n<half)return a;
  auto bounds=applyBounds(k,shift,lo,hi,a);
  Packet b=infer(k+half,shift,bounds.first,bounds.second,len-half,base,precision);
  return combine(std::move(a),std::move(b));
}
// Independent full band macro (including all intermediate negative bands).
void referenceBand(Orbit &o){
  Z T=Z(10)<<o.k,z=o.q; U k=o.k;
  while(3*z<=T+k+2)z*=3;
  if(z==T+k){o.halted=true;return;}
  if(z==T+k+2){o.k++;o.q=3*k+15;return;}
  Z u=3*z;
  if(u<=3*T+k){o.k++;o.q=u+3-T;}
  else{o.k+=2;o.q=u+6-3*T;}
}
void referenceReturn(Orbit&o){
  do{referenceBand(o);}while(!o.halted && o.q>(Z(10)<<o.k)-2);
}
void advance(Orbit&o,U stop,U base,U precision){
  Packet p=infer(o.k,0,o.q,o.q,stop-o.k,base,precision);
  if(p.n){o.q=p.M*o.q+3*p.D-((10*p.C)<<o.k);o.k+=p.n;o.blocks++;o.batched+=p.n;o.maxa=std::max(o.maxa,p.maxa);}else one(o);
}
void selftest(){
  U checked=0,halts=0,negative=0;
  std::mt19937_64 gen(0x424236);
  // Exhaust small positive-band states; include rare halting and skip exits.
  for(U k=0;k<10;++k){
    U bound=(10UL<<k)-2;
    for(U q=k+6;q<=bound;q+=2){
      Orbit a{k,Z(q)},b=a;
      one(a);referenceReturn(b);
      if(a.k!=b.k||a.halted!=b.halted||(!a.halted&&a.q!=b.q))throw std::runtime_error("direct/reference mismatch");
      ++checked;halts+=a.halted;negative+=a.exceptions;
    }
  }
  U batches=0;
  for(U trial=0;trial<2000;++trial){
    U k=1+gen()%512,lim=k+1+gen()%200,base=1+gen()%64,prec=1+gen()%5;
    Z q=0;
    for(U pos=0;pos<k+4;pos+=64){Z word=gen();q+=(word<<pos);}
    q%=((Z(10)<<k)-k-10);q+=k+6;
    if(mpz_fdiv_ui(q.get_mpz_t(),2)!=k%2)++q;
    Orbit a{k,q},b=a;
    while(a.k<lim&&!a.halted){
      advance(a,lim,base,prec);
      while(b.k<a.k&&!b.halted)referenceReturn(b);
      if(a.k!=b.k||a.halted!=b.halted||(!a.halted&&a.q!=b.q))throw std::runtime_error("packet/reference mismatch");
      ++batches;
    }
  }
  // Direct equality on three authentic prefixes.
  for(int m:{252,421,754}){Orbit a=seed(m),b=a;while(a.k<10000&&!a.halted)advance(a,10000,64,3);while(b.k<a.k&&!b.halted)referenceReturn(b);if(a.k!=b.k||a.halted!=b.halted||(!a.halted&&a.q!=b.q))throw std::runtime_error("root mismatch");}
  std::cout<<"selftest direct="<<checked<<" halts="<<halts<<" negative="<<negative<<" randomized_packets="<<batches<<" exact_root_prefixes=3\n";
}
int main(int argc,char**argv){
  if(argc==2 && std::string(argv[1])=="selftest"){selftest();return 0;}
  if(argc<4){std::cerr<<"usage: dyadic-packet limit base machine [verify] [precision]\n";return 2;}
  U n=std::stoul(argv[1]),base=std::stoul(argv[2]);int m=std::stoi(argv[3]);bool verify=argc>4;U precision=argc>5?std::stoul(argv[5]):3;
  if(n>1000000000UL||base<1||precision<1||precision>16)throw std::runtime_error("parameters");
  Orbit o=seed(m),ref=o;auto t0=std::chrono::steady_clock::now();
  while(o.k<n&&!o.halted){U old=o.k;advance(o,n,base,precision);
    if(verify){while(ref.k<o.k&&!ref.halted)referenceReturn(ref);if(ref.k!=o.k||(!o.halted&&ref.q!=o.q)||ref.halted!=o.halted)throw std::runtime_error("mismatch at "+std::to_string(old));}
  }
  std::cout<<"machine="<<m<<" band="<<o.k<<" halt="<<o.halted<<" exceptions="<<o.exceptions<<" direct="<<o.direct<<" blocks="<<o.blocks<<" batched="<<o.batched<<" maxa="<<o.maxa<<" bits="<<mpz_sizeinbase(o.q.get_mpz_t(),2)<<" qmod1="<<mpz_fdiv_ui(o.q.get_mpz_t(),1000000007)<<" qmod2="<<mpz_fdiv_ui(o.q.get_mpz_t(),1000000009)<<" leaves="<<stats.leaves<<" joins="<<stats.joins<<" uncertain="<<stats.uncertain<<" coarsens="<<stats.coarsens<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()<<"\n";
}
