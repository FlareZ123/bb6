// Exact divide-and-conquer Space Needle trajectory. GMP, C++17.
// No speculative extension across an actual power of two.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using U = unsigned long;
using Z = mpz_class;
using W = unsigned __int128;
using I = __int128;
static_assert(sizeof(U)==8, "requires 64-bit unsigned long");
static constexpr U BASE=48;

static Z fromWide(W x) {
  U lo=U(x), hi=U(x>>64);
  if (!hi) return Z(lo);
  U a[2]={lo,hi}; Z r;
  mpz_import(r.get_mpz_t(),2,-1,sizeof(U),0,0,a);
  return r;
}
static Z fromSigned(I x) {
  if(x>=0) return fromWide(W(x));
  return -fromWide(W(-x));
}
static Z low(const Z& x,U h) {
  Z r; mpz_fdiv_r_2exp(r.get_mpz_t(),x.get_mpz_t(),h);return r;
}
static U bits(const Z& x) {return x==0?0:mpz_sizeinbase(x.get_mpz_t(),2);}
static U val(const Z& x) {assert(x>0);return mpz_scan1(x.get_mpz_t(),0);}
static bool power2(const Z& x) {return x>0 && val(x)+1==bits(x);}
static Z ext(const Z& x,U m) {
  assert(m>=1&&x>0&&val(x)==m-1);
  Z q=x>>m; q*=3; q+=x; q+=m-1; return q;
}
struct Aff {Z a=1,c=0; U s=0,k=0;};
static Aff join(Aff f,const Aff& g) {
  if(!g.k)return f;
  if(!f.k)return g;
  f.c=g.a*f.c+(g.c<<f.s);
  f.a*=g.a; f.s+=g.s;f.k+=g.k;return f;
}
static void addStep(Aff& f,U m) {
  assert(m>=1);
  // D=2^m+3. Signed c=2^(m-1)*(2m-5).
  Z c=2*Z(m)-5; c<<=m-1+f.s;
  f.c=(f.c<<m)+3*f.c+c;
  f.a=(f.a<<m)+3*f.a; f.s+=m;++f.k;
}
static Z apply(const Aff& f,const Z& x) {
  if(!f.k)return x;
  Z r=f.a*x+f.c;
  if(!mpz_divisible_2exp_p(r.get_mpz_t(),f.s))
    throw std::runtime_error("nonexact affine division");
  mpz_fdiv_q_2exp(r.get_mpz_t(),r.get_mpz_t(),f.s);
  return r;
}
struct Stats {
  U done=0,offset=0,maxv=0,priorMax=0,totalS=0;
  bool verbose=false;
  std::array<U,64> hist{};
  U overflow=0;
  void visit(U v) {
    if(v>maxv)maxv=v;
    if(v>priorMax) {
      priorMax=v;
      if(verbose)std::cout<<"RECORD input_index="<<offset+done
        <<" v="<<v<<"\n";
    }
    ++done; totalS+=v+1;
    if(v<hist.size())++hist[v];else ++overflow;
  }
};
static void visit(Stats* st,U m){if(st)st->visit(m-1);}
static Aff leaf(U x,U h,U limit,Stats* st) {
  assert(h<=BASE);
  W a=1;I c=0;U s=0,k=0;
  while(x&&k<limit) {
    U m=U(__builtin_ctzl(x))+1;
    assert(m<=h-s);
    U D=(U(1)<<m)+3;
    I C=I(2*long(m)-5)*I(U(1)<<(m-1));
    c=I(D)*c+C*I(W(1)<<s);a*=D;s+=m;++k;
    visit(st,m);
    // ext(x,m) = x+m-1+3*floor(x/2^m), including prepared powers.
    x=(x+m-1+3*(x>>m))&((U(1)<<(h-s))-1);
  }
  return {fromWide(a),fromSigned(c),s,k};
}
// Precondition: 0<=x<2^h. Return maximal number <=limit of steps
// whose valuation is determined by the residual bit budget.
// The stats visit order is the exact chronological valuation word.
static Aff segment(const Z& x,U h,U limit,Stats* st=nullptr) {
  if(!h||!limit||x==0)return {};
  assert(x>0&&bits(x)<=h);
  if(h<=BASE)return leaf(x.get_ui(),h,limit,st);
  U half=h/2;
  Aff f=segment(low(x,half),half,limit,st);
  if(f.k==limit)return f;
  Z y=low(apply(f,x),h-f.s);
  if(y==0)return f;
  U m=val(y)+1;
  if(f.s+m<=half||f.s+m>h)
    throw std::runtime_error("crossing edge violates budget");
  visit(st,m);
  Z z=low(ext(y,m),h-f.s-m);
  addStep(f,m);
  Aff g=segment(z,h-f.s,limit-f.k,st);
  return join(std::move(f),g);
}
static Aff naiveSegment(Z x,U h,U limit,Stats* st=nullptr) {
  Aff f;
  while(x&&f.k<limit) {
    U m=val(x)+1;assert(m<=h-f.s);
    visit(st,m);x=low(ext(x,m),h-f.s-m);addStep(f,m);
  }
  return f;
}
struct Result {Z b;U done;bool halt;Stats stats;};
static Result run(Z b,U steps,U offset=0,U prevMax=0,bool verbose=false) {
  if(b<2)throw std::runtime_error("seed must be >=2");
  Stats st;st.offset=offset;st.priorMax=prevMax;st.verbose=verbose;
  auto t=std::chrono::steady_clock::now();
  while(st.done<steps) {
    U h=bits(b)-1;
    Z x=low(b,h);
    // h is floor(log2 b). A zero residue here is EXACTLY a power of 2.
    if(!x)break;
    U before=st.done;
    Aff f=segment(x,h,steps-before,&st);
    if(!f.k||f.k!=st.done-before)throw std::runtime_error("no progress or stats mismatch");
    Z next=apply(f,b);
    if(next<=b)throw std::runtime_error("monotonicity failure");
    b=std::move(next);
    if(verbose)std::cout<<"BLOCK end="<<offset+st.done<<" steps="<<f.k
      <<" consumed="<<f.s<<" budget="<<h<<" bits="<<bits(b)
      <<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()
      <<std::endl;
  }
  return {b,st.done,power2(b),st};
}
static Z randomBits(std::mt19937_64& rng,U h) {
  Z x=0;for(U i=0;i<h;i+=64){x<<=64;x+=U(rng());}return low(x,h);
}
static U fnv(const Z& x) {
  size_t n=0;std::vector<U> v((bits(x)+63)/64);
  mpz_export(v.data(),&n,-1,sizeof(U),0,0,x.get_mpz_t());
  U h=0xcbf29ce484222325UL;
  for(size_t i=0;i<n;++i){h^=v[i];h*=0x100000001b3UL;}
  return h;
}
static void check(bool b,const char* why){if(!b)throw std::runtime_error(why);}
static void selftest() {
  std::mt19937_64 rng(20261201);
  U checked=0;
  for(U i=0;i<10000;++i) {
    U h=1+rng()%2048,k=1+rng()%1000;
    Z x=randomBits(rng,h);
    if(i%3==0)x=low(x<<(rng()%h),h);
    Stats a,b;Aff f=segment(x,h,k,&a),g=naiveSegment(x,h,k,&b);
    check(f.s==g.s&&f.k==g.k&&f.a==g.a&&f.c==g.c,"segment mismatch");
    check(a.done==b.done&&a.hist==b.hist&&a.maxv==b.maxv&&a.totalS==b.totalS&&a.overflow==b.overflow,"stats mismatch");
    checked+=f.k;
  }
  for(U i=0;i<2000;++i) {
    Z b=2+randomBits(rng,1+rng()%256),z=b;U n=1+rng()%200,j=0;
    while(j<n&&!power2(z)){z=ext(z,val(z)+1);++j;}
    auto r=run(b,n);
    check(r.done==j&&r.b==z&&r.halt==power2(z),"actual trajectory mismatch");
  }
  // Prepared terminal and immediate-terminal cases.
  for(U h=1;h<=512;++h) {
    Z b=Z(1)<<h;auto r=run(b,5);
    check(r.done==0&&r.halt&&r.b==b,"power-of-two guard failed");
  }
  auto r=run(6,250000);
  check(r.done==250000&&!r.halt&&bits(r.b)==235224
        &&fnv(r.b)==0x03d5d5032e47181aUL&&r.stats.maxv==17,
        "external 250k checkpoint mismatch");
  std::cout<<"SELFTEST PASS segment_cases=10000 segment_steps="<<checked
    <<" prepared_cases=2000 powers=512 external_250k=match\n";
}
static Z load(const std::string& path) {
  if(path=="seed3")return 3;
  if(path=="seed6")return 6;
  std::ifstream f(path,std::ios::binary|std::ios::ate);
  if(!f)throw std::runtime_error("cannot open input");
  auto n=f.tellg();if(n<=0)throw std::runtime_error("empty input");
  std::vector<unsigned char> data(static_cast<size_t>(n));f.seekg(0);
  if(!f.read(reinterpret_cast<char*>(data.data()),n)||!data.front())
    throw std::runtime_error("noncanonical or truncated input");
  Z b;mpz_import(b.get_mpz_t(),data.size(),1,1,1,0,data.data());return b;
}
static void save(const Z& b,const std::string& path) {
  size_t n=0;std::vector<unsigned char> data((bits(b)+7)/8);
  mpz_export(data.data(),&n,1,1,1,0,b.get_mpz_t());
  std::ofstream f(path,std::ios::binary|std::ios::trunc);
  if(!f||!f.write(reinterpret_cast<const char*>(data.data()),n))
    throw std::runtime_error("cannot write output");
}
int main(int argc,char** argv) {
  try {
    if(argc==2&&std::string(argv[1])=="--selftest"){selftest();return 0;}
    if(argc!=7||std::string(argv[1])!="--run"){
      std::cerr<<"usage: needle-recursive --selftest | --run STEPS INPUT OUTPUT OFFSET PREVIOUS_MAX\n";return 2;
    }
    U steps=std::stoul(argv[2]),offset=std::stoul(argv[5]),maxv=std::stoul(argv[6]);
    if(steps>std::numeric_limits<U>::max()-offset)throw std::runtime_error("index overflow");
    Z b=load(argv[3]);
    std::cout<<"START offset="<<offset<<" bits="<<bits(b)<<" v="<<val(b)<<std::endl;
    auto r=run(std::move(b),steps,offset,maxv,true);
    save(r.b,argv[4]);
    std::cout<<"FINAL index="<<offset+r.done<<" updates="<<r.done
      <<" bits="<<bits(r.b)<<" v="<<val(r.b)<<" halt="<<r.halt
      <<" maxv_extension="<<r.stats.maxv<<" totalS="<<r.stats.totalS
      <<" fnv="<<std::hex<<std::setw(16)<<std::setfill('0')<<fnv(r.b)<<std::dec<<"\n";
    for(U v=0;v<r.stats.hist.size();++v)if(r.stats.hist[v])
      std::cout<<"HIST "<<v<<" "<<r.stats.hist[v]<<"\n";
    std::cout<<"HIST_GE64 "<<r.stats.overflow<<"\n";
    return 0;
  }catch(const std::exception& e){std::cerr<<"ERROR: "<<e.what()<<"\n";return 1;}
}
