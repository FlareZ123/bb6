// Relaxed exact affine-cylinder sieve for F321 direct-HM frontier.
// It intentionally omits the high guard: this only enlarges the candidate set.
// No floating point arithmetic is used.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <algorithm>
#include <cassert>
#include <limits>
#include <string>
using U=uint64_t;
struct AP { U k,dk,n,x,dx,y,dy; };
struct Low { U k,dk,n,l,dl,c,d; };
U calls=0, vcalls=0, starts=0, occurrences=0, maxweight=0, survivors=0, stems=0;
U threshold=128;
std::string mode="far";
// On a singleton every slope is zero. This also keeps all arithmetic small.
AP restrictAP(AP a,U r,U m) {
    if(r>=a.n) return {0,0,0,0,0,0,0};
    a.k+=a.dk*r; a.x+=a.dx*r; a.y+=a.dy*r;
    a.n=1+(a.n-1-r)/m;
    if(a.n==1) a.dk=a.dx=a.dy=0;
    else { a.dk*=m; a.dx*=m; a.dy*=m; }
    return a;
}
Low restrictLow(Low a,U r,U m) {
    if(r>=a.n) return {0,0,0,0,0,0,0};
    a.k+=a.dk*r; a.l+=a.dl*r;
    a.n=1+(a.n-1-r)/m;
    if(a.n==1) a.dk=a.dl=0;
    else { a.dk*=m; a.dl*=m; }
    return a;
}
// For an affine function f(t)=b+s*t, f(t)=target mod m
// has either no solution or one residue class modulo m/gcd(s,m).
template <class F> void congr(U b,U s,U m,U target,F f) {
    U mod=m/std::gcd(s,m);
    for(U r=0;r<mod;r++) if((b%m+(s%m)*r)%m==target) { f(r,mod); return; }
}
void virt(AP a,U w) {
    if(!a.n) return;
    ++vcalls; maxweight=std::max(maxweight,w);
    if(w>=threshold) {
        ++survivors;
        if(survivors<=20) std::cerr<<"survivor k="<<a.k<<" dk="<<a.dk<<" n="<<a.n
            <<" weight="<<w<<" x="<<a.x<<" y="<<a.y<<"\n";
        return;
    }
    congr(a.y,a.dy,2,0,[&](U r,U m){
        AP b=restrictAP(a,r,m); if(!b.n)return;
        assert(b.y%2==0&&b.dy%2==0);
        b.y/=2;b.dy/=2;b.x+=b.y+7;b.dx+=b.dy;
        virt(b,w+1);
    });
    congr(a.x,a.dx,4,0,[&](U r,U m){
        AP b=restrictAP(a,r,m); if(!b.n)return;
        assert(b.x%4==0&&b.dx%4==0);
        b.x/=4;b.dx/=4;b.y+=3*b.x+42;b.dy+=3*b.dx;
        virt(b,w+2);
    });
}
void test(Low a) {
    if(mode=="far") congr(a.l,a.dl,4,0,[&](U r,U m){
        Low b=restrictLow(a,r,m);if(!b.n)return;
        assert(b.l%4==0&&b.dl%4==0);
        U x=b.l/4,dx=b.dl/4;
        ++starts; occurrences+=b.n;
        virt({b.k,b.dk,b.n,x,dx,3*x+7*(3-b.c),3*dx},0);
    });
    if(mode=="equal" && a.c==1) congr(a.l,a.dl,2,0,[&](U r,U m){
        Low b=restrictLow(a,r,m);if(!b.n)return;
        assert(b.l%2==0&&b.dl%2==0);
        U y=b.l/2,dy=b.dl/2;
        ++starts; occurrences+=b.n;
        virt({b.k,b.dk,b.n,y+7,dy,y,dy},0);
    });
}
// Called only when all parameters in a satisfy the current direct-Middle signature.
void stem(Low a,U depth,U D) {
    if(!a.n)return;
    ++stems;
    assert(a.l%8==(a.c==1?0:4) && a.dl%8==0);
    if(depth>=D)return;
    for(U c=1;c<=2;c++)for(U drop=0;drop<=1;drop++){
        U d=a.d+drop;
        Low b={a.k,a.dk,a.n,a.l/4+7*(c+3+24*a.k+21-d),
          a.dl/4+168*a.dk,c,d};
        test(b);
        congr(b.l,b.dl,8,c==1?0:4,[&](U r,U m){
            Low s=restrictLow(b,r,m);
            if(s.n) stem(s,depth+1,D);
        });
    }
}
U log2floor(U n){assert(n);return 63-__builtin_clzll(n);}
int main(int argc,char**argv){
    U lo=argc>1?std::stoull(argv[1]):6;
    U hi=argc>2?std::stoull(argv[2]):((1ULL<<32)-1);
    threshold=argc>3?std::stoull(argv[3]):128;
    mode=argc>4?argv[4]:"far";
    assert((mode=="far"||mode=="equal")&&6<=lo&&lo<=hi&&hi<=(1ULL<<40)&&threshold<=128);
    U D=(log2floor(42*hi+44)+2)/2+5;
    Low init={lo,hi>lo?1ULL:0ULL,hi-lo+1,168*lo+176,hi>lo?168ULL:0ULL,1,0};
    test(init);
    stem(init,0,D);
    init.c=2;test(init); // initial phase two has no direct predecessor (L=0 mod 8).
    std::cout<<"mode="<<mode<<" lo="<<lo<<" hi="<<hi<<" D="<<D<<" threshold="<<threshold
       <<" stems="<<stems<<" affine_seeds="<<starts<<" seed_occurrences="<<occurrences
       <<" virtual_nodes="<<vcalls<<" maxweight="<<maxweight<<" survivors="<<survivors<<"\n";
    return survivors?2:0;
}
