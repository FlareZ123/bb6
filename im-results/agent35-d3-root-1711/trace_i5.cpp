// Independent exact integer DRegular + fixed-tail packet replay.
// Model evidence only. Compile: g++ -O3 -std=c++17 trace_i5.cpp -lgmpxx -lgmp -o trace_i5
#include <gmpxx.h>
#include <iostream>
#include <optional>
#include <tuple>
#include <string>
using N = mpz_class;
struct L { N a; unsigned q=0,b=0; };
unsigned mod(const N& a,unsigned m) {return mpz_fdiv_ui(a.get_mpz_t(),m);}
std::optional<L> next(const L& s) {
 auto [a,q,b]=s; unsigned rem=mod(a,3); N k=a/3;
 if(rem==2) { if(q==0) return L{8*k+9}; if(q==1) return L{8*k+10+b}; return L{8*k+10,q-1,b}; }
 --k;
 if(rem==0) { if(!q) return L{8*k+11}; unsigned d=q-1+4*((b+1)/3); switch((b+1)%3){case 0:return L{8*k+11+2*d};case 1:return L{8*k+13+2*d};default:return L{8*k+7+2*d,1,5};} }
 if(!q) return L{8*k+5,1,5}; if(b==0) return L{8*k+5,1,2*q+5}; if(b==1) return {}; if(b==2) return L{8*k+9,q+1,0}; return L{8*k+9,q+2,b-3};
}
struct P {N a; unsigned q,p;};
std::optional<L> resolve(const L&s,bool verbose) {
 auto [a,q,b]=s; if(q<2||b!=1||mod(a,3)!=1)return {};
 unsigned rem=mod(a,9); N t=(a-rem)/9;
 if(rem==1) {--t;rem=10;}
 P c;
 if(rem==4) c={24*t+5,0,2*q};
 else if(rem==10)c={24*t+21,0,2*q};
 else if(rem==7&&q>=3)c={64*t+33,2,2*q-3};
 else return {};
 if(verbose) std::cout<<" initial packet a_mod243="<<mod(c.a,243)<<" q="<<c.q<<" p="<<c.p<<" path=";
 while(true){
   unsigned r=mod(c.a,3); if(r==2&&c.q) {if(verbose)std::cout<<'B';c.a=8*((c.a-2)/3)+10;--c.q;}
   else if(r==1&&c.a>=4&&c.p>=3){if(verbose)std::cout<<'E';c.a=8*((c.a-4)/3)+9;c.q+=2;c.p-=3;}
   else break;
 }
 unsigned r=mod(c.a,3); if(verbose) std::cout<<" terminal a_mod243="<<mod(c.a,243)<<" q="<<c.q<<" p="<<c.p<<" r="<<r<<"\n";
 if(r==0){N k=(c.a-3)/3;unsigned v=c.p/3;switch(c.p%3){case 0:return L{8*k+17+2*c.q+8*v};case 1:return L{8*k+29+2*c.q+8*v};case 2:return L{8*k+11+2*c.q+8*v,3,2};}}
 if(r==2&&c.q==0)return L{8*((c.a-2)/3)+9+c.p,1,5};
 if(r==1&&c.p==1)return L{c.a,c.q+2,5};
 return {};
}
int main(int argc,char**argv){unsigned long limit=argc>1?std::stoul(argv[1]):200000; L s{5}; unsigned long reg=0,seg=0,ep=0; while(reg<limit){auto d=next(s); if(d){s=std::move(*d);++reg;++seg;continue;} ++ep; std::cout<<"episode="<<ep<<" reg="<<reg<<" segment="<<seg<<" a_mod729="<<mod(s.a,729)<<" q="<<s.q<<" b="<<s.b<<" bits="<<mpz_sizeinbase(s.a.get_mpz_t(),2)<<"\n";auto out=resolve(s,true);if(!out){std::cout<<"UNCLASSIFIED\n";break;}s=std::move(*out);std::cout<<"out a_mod729="<<mod(s.a,729)<<" q="<<s.q<<" b="<<s.b<<"\n";seg=0;}}
