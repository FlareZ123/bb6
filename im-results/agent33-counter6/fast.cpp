#include <gmpxx.h>
#include <cstdint>
#include <iostream>
#include <vector>
#include <chrono>
#include <cassert>
#include <bit>
using U = uint64_t;
struct Segment { mpz_class y; U odds; };
std::vector<mpz_class> powers;
void init_powers(unsigned maxk) { powers = {3}; for (unsigned k=1;k<=maxk;++k) powers.push_back(powers.back()*powers.back()); }
Segment low(unsigned k, const mpz_class& x) {
    const U n=U(1)<<k;
    assert(x>=0);
    if (k<=5) {
        U v=x.get_ui(), odds=0;
        for (U i=0;i<n;++i){odds+=v&1;v+=v>>1;}
        return {mpz_class(v),odds};
    }
    const U h=n/2;
    mpz_class q,r;
    mpz_fdiv_q_2exp(q.get_mpz_t(),x.get_mpz_t(),h);
    mpz_fdiv_r_2exp(r.get_mpz_t(),x.get_mpz_t(),h);
    Segment a=low(k-1,r);
    mpz_class mid=q*powers[k-1]+a.y;
    mpz_fdiv_q_2exp(q.get_mpz_t(),mid.get_mpz_t(),h);
    mpz_fdiv_r_2exp(r.get_mpz_t(),mid.get_mpz_t(),h);
    Segment b=low(k-1,r);
    return {q*powers[k-1]+b.y,a.odds+b.odds};
}
Segment advance(unsigned k, const mpz_class& x) {
    const U n=U(1)<<k;
    mpz_class q,r;
    mpz_fdiv_q_2exp(q.get_mpz_t(),x.get_mpz_t(),n);
    mpz_fdiv_r_2exp(r.get_mpz_t(),x.get_mpz_t(),n);
    Segment a=low(k,r);
    a.y+=q*powers[k];
    return a;
}
void selftest() {
    gmp_randclass rng(gmp_randinit_default);rng.seed(20261129);
    for(unsigned i=0;i<1000;++i){
        unsigned k=i%10;mpz_class y=rng.get_z_bits(i%700), v=y;U odds=0;
        for(U j=0;j<(U(1)<<k);++j){odds+=mpz_odd_p(v.get_mpz_t());v+=v/2;}
        Segment s=advance(k,y);assert(s.y==v && s.odds==odds);
    }
    std::cerr<<"selftest OK\n";
}
int main(int argc,char**argv){
    unsigned cap=argc>1?std::stoul(argv[1]):26;
    init_powers(cap>10?cap:10);selftest();
    U d=argc>2?std::stoull(argv[2]):105136599;
    mpz_class y=10; bool p=true; U total=0,oddTotal=0;
    auto begin=std::chrono::steady_clock::now();
    while(d){
        unsigned k=std::min<unsigned>(cap,63-std::countl_zero(d));
        U n=U(1)<<k;
        Segment s=advance(k,y);
        U free=(s.odds+U(p))/2;
        U paid=n-free; assert(paid<=d);
        p=p^(s.odds&1);d-=paid; y=std::move(s.y); total+=n;oddTotal+=s.odds;
        auto secs=std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count();
        std::cerr<<"n="<<total<<" odds="<<oddTotal<<" d="<<d<<" p="<<p<<" ybits="<<mpz_sizeinbase(y.get_mpz_t(),2)<<" ymod256="<<mpz_fdiv_ui(y.get_mpz_t(),256)<<" seconds="<<secs<<"\n";
    }
    if(p && mpz_odd_p(y.get_mpz_t())){y+=y/2;p=false;++total;++oddTotal;}
    U mod=mpz_fdiv_ui(y.get_mpz_t(),4);
    bool halt=p?mod==0:mod==3;
    std::cout<<"terminal n="<<total<<" odds="<<oddTotal<<" phase="<<p<<" ybits="<<mpz_sizeinbase(y.get_mpz_t(),2)<<" ymod256="<<mpz_fdiv_ui(y.get_mpz_t(),256)<<" halt="<<halt<<"\n";
    if(!halt){mpz_class next;if(p)next=(9*y-26)/4;else if(mod%2==0)next=3*y/2-6;else next=(9*y-29)/4;std::cout<<"next d bits="<<mpz_sizeinbase(next.get_mpz_t(),2)<<" next d mod256="<<mpz_fdiv_ui(next.get_mpz_t(),256)<<"\n";}
}
