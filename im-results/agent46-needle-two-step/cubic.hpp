#pragma once
#include <cstdint>
#include <cassert>
namespace needle_cubic {
using I=__int128_t; using U=__uint128_t;
struct E { I a,b; };
inline E mul(E x,E y){return {x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a-x.b*y.b};}
inline E conj(E x){return {x.a-x.b,-x.b};}
inline I norm(E x){return x.a*x.a-x.a*x.b+x.b*x.b;}
inline int mod3(I x){int r=x%3;return r<0?r+3:r;}
inline I nearest(I a,I n){ I q=a/n,r=a%n; if(2*r>=n)++q; else if(2*r< -n)--q; return q; }
inline E rem(E a,E b){I n=norm(b); E p=mul(a,conj(b)); E q=mul({nearest(p.a,n),nearest(p.b,n)},b);return {a.a-q.a,a.b-q.b};}
// 0,1,2 encode 1,omega,omega^2; -1 is zero (non-coprime).
// Caller supplies coordinates |a_i|,|b_i| <= 2^60 and primary b.
inline int cubic(E a,E b){
    assert(mod3(b.a)==1 && mod3(b.b)==0); int e=0;
    while(norm(b)>1){
        a=rem(a,b); if(a.a==0&&a.b==0)return -1;
        while(mod3(a.a+a.b)==0){e=mod3(e+(b.a-1)/3);a={(2*a.a-a.b)/3,(a.a+a.b)/3};}
        int k=0;while(mod3(a.b)){a=mul(a,{0,1});++k;assert(k<=2);}
        if(mod3(a.a)==2)a={-a.a,-a.b};
        e=mod3(e-k*mod3((norm(b)-1)/3));E t=b;b=a;a=t;
    }
    return e;
}
inline uint64_t pow2mod(uint64_t e,uint64_t m){
    uint64_t r=1%m,b=2%m;
    while(e){if(e&1)r=(U(r)*b)%m;e>>=1;if(e)b=(U(b)*b)%m;}
    return r;
}
// Valid for even m>=2 and |u|<2^59. Large coefficients must use Python reference or skip.
inline int symbol(uint64_t m,int64_t u){
    assert(m>=2 && !(m&1) && u>-(int64_t(1)<<59) && u<(int64_t(1)<<59));
    if(!u)return -1;
    uint64_t v=u<0?-u:u;int j=0;while(v%3==0){v/=3;++j;}
    I x9=pow2mod(m/2,9);E p=m%4==0?E{-2,x9-1}:E{x9-1,x9+1};
    int e3=mod3(2*((norm(p)-1)/3+(p.a-1)/3));
    if(v==1)return mod3(j*e3);
    I x=pow2mod(m/2,v); E a=m%4==0?E{-2,x-1}:E{x-1,x+1};
    int e=cubic(a,{v%3==1?I(v):-I(v),0});return e<0?-1:mod3(e+j*e3);
}
inline bool maybe(uint64_t m,uint64_t n,int64_t C){
    if(m&1)return true;
    if(C<=-(int64_t(1)<<59)||C>=(int64_t(1)<<59))return true;
    int e=symbol(m,-C);return e>=0&&e==int((n%3)*(m%4==0?1:2)%3);
}
}
