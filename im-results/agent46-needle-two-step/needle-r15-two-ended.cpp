#include "window-product-two-ended.hpp"
#include "../agent20-needle-coprime/needle-modular.hpp"
#include "cubic.hpp"
#include <iostream>
#include <chrono>
#include <array>
#include <thread>
#include <mutex>
#include <numeric>
#include <cstdlib>
namespace nw=needle_window2;namespace nm=needle_modular;
using U=unsigned long;using Z=mpz_class;
constexpr U r=15,N=205891132094649UL,a=(N+5)/2,n=2*r*a,E=n+a;
constexpr U ct=78592230,cf=73165356;
// j=0 terminal, j=1 ordinary m=3 parent, j=2 cancellation feeder.
static int64_t C(U m,int j){return j==1?47-22*int64_t(m):5-2*int64_t(m);}
static U absu(int64_t c){return c<0?-c:c;}
static U bitu(U u){return u?64-__builtin_clzl(u):0;}
static bool jacobi_maybe(U m,U e,int64_t c){if(m<3||c>=0)return true;U u=-c;Z x=U((__uint128_t(needle_cubic::pow2mod(m,u))+3)%u),v=u;int s=mpz_jacobi(x.get_mpz_t(),v.get_mpz_t());if(u%4==3)s=-s;return s==((e&1)?-1:1);}
static bool rot2(U m,U e,int64_t c){
 if(m<64||!c)return false;U q=e/m,s=e%m,H=bitu(absu(c));
 if((8*q+4)/5+s<m&&H<m){if(s||(q%2==0&&c>0)||(q%2==1&&c<0))return true;U v=absu(c),k=0;while(v%3==0){v/=3;++k;}if(k!=q||v!=1)return true;}
 return s&&(8*(q+1)+4)/5<m&&H+m-s<m;
}
static bool rot3(U m){int64_t c=C(m,2),d=c-int64_t(N);if(!d||!c||m<64)return false;U s1=E%m,s2=(a+__builtin_ctzl(absu(d)))%m;if(s1==s2||!s1||!s2)return false;U HC=bitu(3*absu(c)),HD=bitu(absu(d));if(a/m<HC)return false;auto good=[&](U h,U e,U H){U q=(e+h)/m,s=(e+h)%m;return s+H+8*((q+4)/5)+2<m;};for(U h:{U(0),(m-E%m)%m,(m-a%m)%m})if(good(h,E,1)&&good(h,a,HD)&&good(h,0,HC))return true;return false;}
static bool direct(U m,int j){Z D=nw::pow2(m)+3,two=2,A,T,c=C(m,j);if(j==1)D*=11;if(j<2){mpz_powm_ui(T.get_mpz_t(),two.get_mpz_t(),n+(j?3:0),D.get_mpz_t());T+=c;}else{mpz_powm_ui(A.get_mpz_t(),two.get_mpz_t(),a,D.get_mpz_t());Z P=0,Nine=1,A2=A*A%D;for(U i=0;i<r;i++){P=(A2*P+Nine*(A-3))%D;Nine*=9;}T=A*P+c;}return mpz_divisible_p(T.get_mpz_t(),D.get_mpz_t());}
using Counts=std::array<std::array<U,8>,3>; // prime, rotation, Jacobi, cubic, low, high, direct rejection, possible parent
std::mutex out;
static Counts scan(U lo,U hi,U base,const std::vector<unsigned char>&mark,U stride,U minWindow){
 Counts counts{};nw::Cache t(stride),f(stride),aa(stride),cc(1);auto st=std::chrono::steady_clock::now();
 for(U m=hi;m>=lo;m--){
 for(int j=0;j<3;j++){if(j==2&&m>cf)continue;auto &k=counts[j];if(mark[m-base]&(1<<j)){k[0]++;continue;}U e=n+(j==1?3:0);int64_t c=C(m,j);
 if(j==2?rot3(m):rot2(m,e,c)){k[1]++;continue;}
 if(j<2&&!jacobi_maybe(m,e,c)){k[2]++;continue;}
 if(j<2&&!needle_cubic::maybe(m,e,c)){k[3]++;continue;}
 auto v=nw::Verdict::inconclusive;if(m>=minWindow){if(j<2)v=nw::test(m,{{e/m,e%m,1,&t},{0,0,Z(c),&cc}});else v=nw::test(m,{{E/m,E%m,1,&f},{a/m,a%m,Z(c)-Z(N),&aa},{0,0,3*Z(c),&cc}});}
 if(v==nw::Verdict::reject){k[4]++;continue;}if(v==nw::Verdict::highReject){k[5]++;continue;}if(m>=minWindow){std::lock_guard<std::mutex> l(out);std::cerr<<"FALLBACK "<<j<<" "<<m<<"\n";}if(direct(m,j)){k[7]++;std::lock_guard<std::mutex> l(out);std::cout<<"POSSIBLE "<<j<<" "<<m<<std::endl;}else k[6]++;
 }
 if(m%1000000==0){std::lock_guard<std::mutex> l(out);std::cerr<<"progress "<<lo<<" "<<m<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-st).count()<<std::endl;}
 }
 {std::lock_guard<std::mutex> l(out);for(int j=0;j<3;j++){U total=std::accumulate(counts[j].begin(),counts[j].end(),0UL),end=j==2?std::min(hi,cf):hi;assert(total==(end>=lo?end-lo+1:0));std::cout<<"COUNTS "<<j<<" "<<lo<<" "<<end;for(auto v:counts[j])std::cout<<" "<<v;std::cout<<" total="<<total<<std::endl;}std::cout<<"CACHE "<<lo<<" builds="<<t.builds+f.builds+aa.builds<<" updates="<<t.updates+f.updates+aa.updates<<" retries="<<t.retries+f.retries+aa.retries<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-st).count()<<std::endl;}
 return counts;
}
int main(int argc,char**argv){if(argc<3){std::cerr<<"lo hi [prime-limit threads stride min-window]\n";return 2;}U lo=std::stoul(argv[1]),hi=std::stoul(argv[2]),lim=argc>3?std::stoul(argv[3]):10000000,threads=argc>4?std::stoul(argv[4]):4,stride=argc>5?std::stoul(argv[5]):4096,minWindow=argc>6?std::stoul(argv[6]):25000000;assert(lo>=1&&lo<=hi&&hi<=ct&&lim>=5&&lim<=10000000&&threads>=1&&threads<=32&&threads<=hi-lo+1);
 auto st=std::chrono::steady_clock::now();std::vector<unsigned char> mark(hi-lo+1);std::vector<uint32_t> spf(lim+1);for(U p=2;p<=lim;p++)if(!spf[p]){spf[p]=p;if(p<=lim/p)for(U j=p*p;j<=lim;j+=p)if(!spf[j])spf[j]=p;}
 for(U p=5;p<=lim;p++)if(spf[p]==p){auto [period,sol]=nm::order_log(p,spf);if(sol==period)continue;U t=nm::powmod(2,n,p),b=nm::powmod(2,n+3,p),f=nm::apmod(r,a,p),first=lo+(sol+period-lo%period)%period;for(U m=first;m<=hi;m+=period){U c=(5+p-2*(m%p)%p)%p,d=(47+p-22*(m%p)%p)%p;if((t+c)%p)mark[m-lo]|=1;if((b+d)%p)mark[m-lo]|=2;if((f+c)%p)mark[m-lo]|=4;}}
 std::cerr<<"sieve seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-st).count()<<std::endl;std::vector<std::thread> v;for(U i=0;i<threads;i++){U l=lo+(hi-lo+1)*i/threads,h=lo+(hi-lo+1)*(i+1)/threads-1;v.emplace_back([&,l,h]{scan(l,h,lo,mark,stride,minWindow);});}for(auto&th:v)th.join();
}
