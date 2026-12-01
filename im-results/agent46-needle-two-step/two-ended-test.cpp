#include "window-product-two-ended.hpp"
#include <iostream>
using namespace needle_window2;
int main(){gmp_randclass rng(gmp_randinit_mt);rng.seed(462015);U lo=0,hi=0,yes=0,inc=0;Cache ca(32),cb(32),cc(1);for(U i=0;i<50000;i++){
 U m=128+i%1000,q=1+i*31%4000,j=i*17%1000,s=i*13%m,t=i*19%m;Z D=pow2(m)+3,C=Z(i%997)-500,cp=power3(q),cq=power3(j),b=-7,aa=2;if(q&1)cp=-cp;if(j&1)cq=-cq;Z S=aa*(cp<<s)+b*(cq<<t)+C;if(i%3==0){Z d=S%D;C-=d;S-=d;}bool hit=mpz_divisible_p(S.get_mpz_t(),D.get_mpz_t());yes+=hit;auto v=test(m,{{q,s,aa,&ca},{j,t,b,&cb},{0,0,C,&cc}});if(v==Verdict::reject){assert(!hit);lo++;}if(v==Verdict::highReject){assert(!hit);hi++;}if(v==Verdict::inconclusive)inc++;}
 std::cout<<"random cases=50000 divisible="<<yes<<" low="<<lo<<" high="<<hi<<" inconclusive="<<inc<<"\n";
 U m=10000;auto v=test(m,{{100,100,1,&ca},{0,0,Z(3),&cc}});assert(v==Verdict::highReject);std::cout<<"forced high rejection passed\n";
}
