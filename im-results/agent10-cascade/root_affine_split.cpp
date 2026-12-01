// Exact interval/low-bit divide-and-conquer simulator for #746.
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>

using u64=uint64_t;
using u128=__uint128_t;
constexpr unsigned P=60;
constexpr u128 UNIT=u128(1)<<P;
constexpr unsigned MAX_A=37;
static u128 pow3u(unsigned a){u128 p=1;while(a--)p*=3;return p;}
static u128 ceil_shift(u128 x,unsigned s){
    if(!s)return x;
    return (x>>s)+((x&((u128(1)<<s)-1))!=0);
}
static u128 scaled_floor(u64 v,u64 k){
    if(k<=P)return u128(v)<<(P-k);
    if(k-P>=64)return 0;
    return v>>(k-P);
}
static u128 scaled_ceil(u64 v,u64 k){
    if(k<=P)return u128(v)<<(P-k);
    if(k-P>=64)return v!=0;
    unsigned d=unsigned(k-P);
    return (v>>d)+((v&((u64(1)<<d)-1))!=0);
}
static u128 gate_ceil(u64 j,u64 k){
    return (8*UNIT<<(j-k))-scaled_floor(2*j+3,k);
}
struct State{
    u64 k=0,steps=0,odd=0,even_jumps=0,odd_jumps=0,max_t=0,denom=0;
    u128 lo=9*UNIT,hi=9*UNIT;
};
struct Aff{
    // x'=(p*x+b+c*2^(k0+4))/2^h.
    mpz_class p,b,c;
    u64 h=0,k0=0,k1=0;
};
static Aff join(Aff&& l,Aff&& r){
    if(l.k1!=r.k0)throw std::runtime_error("level mismatch");
    Aff z;
    z.p=l.p*r.p;
    z.b=r.p*l.b+(r.b<<l.h);
    z.c=r.p*l.c+(r.c<<(l.h+r.k0-l.k0));
    z.h=l.h+r.h; z.k0=l.k0;z.k1=r.k1;
    return z;
}
static u64 cap(u64 n){return 4*n+128;}
static mpz_class trunc(const mpz_class& x,u64 bits){
    mpz_class y;
    mpz_fdiv_r_2exp(y.get_mpz_t(),x.get_mpz_t(),bits);
    return y;
}
// Optional untrusted trace consumer; null in the ordinary simulator.
static void (*tokenObserver)(unsigned,unsigned)=nullptr;
static Aff leaf(const mpz_class& low,u64 bits,State& s){
    const u64 k=s.k,v=2*k+5;
    // lo > floor(exact lower gate) certifies x != G(k).
    if(s.lo<=8*UNIT-scaled_ceil(2*k+3,k))
        throw std::runtime_error("uncertain fatal gate at step "+std::to_string(s.steps));
    unsigned width=unsigned(std::min<u64>(bits,64));
    if(!width)throw std::runtime_error("zero available low precision");
    u64 sum=low.get_ui()+v;
    if(k+4<64)sum+=u64(1)<<(k+4);
    if(width<64)sum&=(u64(1)<<width)-1;
    if(!sum)throw std::runtime_error("insufficient low precision at step "+std::to_string(s.steps));
    unsigned h=__builtin_ctzll(sum);
    if(h==0||h>=width||h-1>MAX_A)
        throw std::runtime_error("unexpected valuation at step "+std::to_string(s.steps));
    unsigned a=h-1;
    u128 p=pow3u(a);
    // At most MAX_A, so the products are below 2^128:
    // x/P <= 17, correction <= 5 at k=0, and 3^37 < 2^59.
    u128 l=(p*(s.lo+16*UNIT+scaled_floor(v,k)))>>h;
    u128 u=ceil_shift(p*(s.hi+16*UNIT+scaled_ceil(v,k)),h);
    u64 j=k;
    while(l>=gate_ceil(j+1,k)){
        ++j;if(j-k>=40)throw std::runtime_error("level-advance overflow guard");
    }
    if(l<gate_ceil(j,k)||u>=gate_ceil(j+1,k))
        throw std::runtime_error("uncertain level at step "+std::to_string(s.steps));
    unsigned delta=unsigned(j-k);
    if(delta>=64)throw std::runtime_error("unexpected level advance");
    if(tokenObserver)tokenObserver(a,delta);
    s.lo=l>>delta;s.hi=ceil_shift(u,delta);
    if(s.hi>17*UNIT||s.lo<UNIT)
        throw std::runtime_error("bad normalized interval");
    ++s.steps;s.denom+=h;s.k=j;
    if(a){++s.odd;++s.odd_jumps;s.max_t=std::max(s.max_t,u64(a-1));}
    else if(j>k)++s.even_jumps;
    Aff z;
    z.p=static_cast<unsigned long>(p);
    z.b=z.p*v;z.c=z.p;z.h=h;z.k0=k;z.k1=j;
    return z;
}
static Aff advance(const mpz_class& low,u64 bits,u64 n,State& s){
    if(n==1)return leaf(low,bits,s);
    u64 nl=n/2,nr=n-nl;
    u64 bl=std::min(bits,cap(nl));
    Aff l=advance(trunc(low,bl),bl,nl,s);
    if(l.h>=bits)throw std::runtime_error("left consumed available low bits");
    u64 br=std::min(bits-l.h,cap(nr));
    u64 need=l.h+br;
    mpz_class mid=l.p*trunc(low,need)+l.b;
    if(l.k0+4<need)
        mid+=trunc(l.c,need-l.k0-4)<<(l.k0+4);
    if(!mpz_divisible_2exp_p(mid.get_mpz_t(),l.h))
        throw std::runtime_error("affine midpoint not integral");
    mpz_fdiv_q_2exp(mid.get_mpz_t(),mid.get_mpz_t(),l.h);
    mpz_fdiv_r_2exp(mid.get_mpz_t(),mid.get_mpz_t(),br);
    Aff r=advance(mid,br,nr,s);
    return join(std::move(l),std::move(r));
}
static mpz_class gate(u64 k){return (mpz_class(8)<<k)-2*k-3;}
static u64 level(const mpz_class& x){
    u64 bits=mpz_sizeinbase(x.get_mpz_t(),2);
    u64 k=bits>=4?bits-4:0;
    while(x>=gate(k+1))++k;
    if(x<gate(k))throw std::runtime_error("reference level failure");
    return k;
}
static mpz_class reference(u64 n){
    mpz_class x=9;
    for(u64 i=0;i<n;++i){
        u64 k=level(x);
        if(x==gate(k))throw std::runtime_error("reference halt at "+std::to_string(i));
        mpz_class z=x+(mpz_class(16)<<k)+2*k+5;
        u64 h=mpz_scan1(z.get_mpz_t(),0);
        mpz_class p;mpz_ui_pow_ui(p.get_mpz_t(),3,h-1);
        mpz_fdiv_q_2exp(z.get_mpz_t(),z.get_mpz_t(),h);
        x=z*p;
    }
    return x;
}
int main(int argc,char** argv){
    try{
        u64 n=argc>1?std::stoull(argv[1]):100000;
        if(n==0||n>1000000000ULL)throw std::runtime_error("n out of range");
        auto start=std::chrono::steady_clock::now();
        State s; Aff a=advance(mpz_class(9),cap(n),n,s);
        mpz_class x=a.p*9+a.b+(a.c<<4);
        if(!mpz_divisible_2exp_p(x.get_mpz_t(),a.h))
            throw std::runtime_error("final affine image not integral");
        mpz_fdiv_q_2exp(x.get_mpz_t(),x.get_mpz_t(),a.h);
        if(level(x)!=s.k)throw std::runtime_error("final level mismatch");
        if(x==gate(s.k))throw std::runtime_error("fatal gate reached at endpoint");
        // Check final interval with exact integer inequalities.
        mpz_class xx=x<<P,lo=mpz_class(static_cast<unsigned long>(s.lo>>64)),hi=mpz_class(static_cast<unsigned long>(s.hi>>64));
        lo=(lo<<64)+static_cast<unsigned long>(s.lo);
        hi=(hi<<64)+static_cast<unsigned long>(s.hi);
        if(xx<(lo<<s.k)||xx>(hi<<s.k))throw std::runtime_error("final interval mismatch");
        if(argc>2&&std::string(argv[2])=="--reference"){
            if(reference(n)!=x)throw std::runtime_error("reference mismatch");
            std::cout<<"reference exact equality PASS\n";
        }
        std::cout<<"steps="<<s.steps<<" level="<<s.k<<" bits="<<mpz_sizeinbase(x.get_mpz_t(),2)
                 <<" odd="<<s.odd<<" odd_level_exits="<<s.odd_jumps<<" even_level_exits="<<s.even_jumps
                 <<" max_t="<<s.max_t<<" total_denominator_bits="<<s.denom
                 <<" final_low64=0x"<<std::hex<<x.get_ui()<<std::dec
                 <<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
        return 0;
    }catch(const std::exception& e){std::cerr<<"STOP (no certification beyond prefix): "<<e.what()<<"\n";return 1;}
}
