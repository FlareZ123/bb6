#include <gmpxx.h>
#include <openssl/sha.h>
#include <iostream>
#include <iomanip>
#include <string>
#include <stdexcept>
#include <chrono>
#include <algorithm>
#include <random>
#include <vector>
#include <fstream>
#include <sstream>
using Z=mpz_class;using U=unsigned long;
Z mod2(const Z&x,U n){Z y;mpz_fdiv_r_2exp(y.get_mpz_t(),x.get_mpz_t(),n);return y;}
Z shr(const Z&x,U n){Z y;mpz_fdiv_q_2exp(y.get_mpz_t(),x.get_mpz_t(),n);return y;}
U bits(const Z&x){return mpz_sizeinbase(x.get_mpz_t(),2);}
U val(const Z&x){return mpz_scan1(x.get_mpz_t(),0);}
struct P{U n=0,S=0,maxv=0;Z A=1,C=0;};
struct Stats{U joins=0,leaves=0,shorts=0,rounds=0,packets=0,direct=0;}stats;
P join(P a,P b){if(!a.n)return b;if(!b.n)return a;P r;r.n=a.n+b.n;r.S=a.S+b.S;r.maxv=std::max(a.maxv,b.maxv);r.A=b.A*a.A;r.C=b.A*a.C+(b.C<<a.S);++stats.joins;return r;}
// x is the residue of (b-1) modulo 2^L. loglo is a fixed lower bound
// on floor(log2(b)) during this block. Only v<loglo is certified.
P leaf(Z x,U L,U len,U loglo){P p;++stats.leaves;
 for(U i=0;i<len;++i){
  Z z=x+1;U v=val(z);if(v+1>L||v>=loglo){++stats.shorts;break;}
  Z a=(Z(1)<<(v+1))+3,c=((Z(2*v)-3)<<v)+3;
  p.A*=a;p.C=a*p.C+(c<<p.S);p.S+=v+1;p.n++;p.maxv=std::max(p.maxv,v);
  Z m=shr(z,v);x+=v+3*shr(m-1,1);L-=v+1;x=mod2(x,L);
 }
 return p;
}
P infer(const Z&x,U L,U len,U loglo,U base=64,U prec=4){
 if(!len)return {};
 U want=prec*len+64;
 if(L>want){++stats.rounds;return infer(mod2(x,want),want,len,loglo,base,prec);}
 if(len<=base)return leaf(x,L,len,loglo);
 U half=len/2;P a=infer(x,L,half,loglo,base,prec);if(a.n<half)return a;
 Z y=a.A*x+a.C;
 if(!mpz_divisible_2exp_p(y.get_mpz_t(),a.S))throw std::runtime_error("nonintegral packet");
 y=mod2(shr(y,a.S),L-a.S);
 P b=infer(y,L-a.S,len-half,loglo,base,prec);return join(std::move(a),std::move(b));
}
// returns false if at terminal, otherwise takes exact step.
bool one(Z&b){U v=val(b);if(v+1==bits(b))return false;b+=v+3*shr(shr(b,v)-1,1);++stats.direct;return true;}
struct Orbit{Z b=6;U n=0,maxv=0,S=0;bool halt=false;};
void advance(Orbit&o,U limit,U base,U prec,U chunk){
 U n=std::min(chunk,limit-o.n),loglo=bits(o.b)-1;U L=prec*n+64;
 P p=infer(mod2(o.b-1,L),L,n,loglo,base,prec);
 if(p.n){Z num=p.A*(o.b-1)+p.C;if(!mpz_divisible_2exp_p(num.get_mpz_t(),p.S))throw std::runtime_error("nonintegral exact image");o.b=shr(num,p.S)+1;o.n+=p.n;o.maxv=std::max(o.maxv,p.maxv);o.S+=p.S;++stats.packets;}
 else {U v=val(o.b);if(!one(o.b)){o.halt=true;return;}++o.n;o.maxv=std::max(o.maxv,v);o.S+=v+1;}
}
std::string hash(const Z&b){size_t n=0;std::vector<unsigned char> data((bits(b)+7)/8);mpz_export(data.data(),&n,1,1,1,0,b.get_mpz_t());unsigned char out[32];SHA256(data.data(),n,out);std::ostringstream s;for(auto u:out)s<<std::hex<<std::setw(2)<<std::setfill('0')<<unsigned(u);return s.str();}
void selftest(){std::mt19937_64 gen(0x424236);U total=0,halts=0;for(U i=0;i<2000;++i){Z b=0;U w=1+gen()%512;for(U j=0;j<w;j+=64){Z z=gen();b+=(z<<j);}b=mod2(b,w)+1;Orbit o{b};Z ref=b;U lim=1+gen()%300,base=1+gen()%100,prec=1+gen()%5,chunk=1+gen()%200,prev=0;while(o.n<lim&&!o.halt){advance(o,lim,base,prec,chunk);while(prev<o.n){if(!one(ref))throw std::runtime_error("missed terminal");++prev;}if(o.b!=ref|| (o.halt&&val(ref)+1!=bits(ref)))throw std::runtime_error("wrong image");++total;}halts+=o.halt;}std::cout<<"selftest batches="<<total<<" halts="<<halts<<"\n";}
void save(const Orbit&o,const std::string&path){
  std::ofstream f(path+".tmp",std::ios::binary);if(!f)throw std::runtime_error("save open");
  f<<o.n<<" "<<o.S<<" "<<o.maxv<<" "<<o.halt<<"\n";
  size_t n=0;std::vector<unsigned char> data((bits(o.b)+7)/8);mpz_export(data.data(),&n,1,1,1,0,o.b.get_mpz_t());f.write(reinterpret_cast<const char*>(data.data()),n);f.close();if(!f)throw std::runtime_error("save failed");if(std::rename((path+".tmp").c_str(),path.c_str()))throw std::runtime_error("rename failed");
}
Orbit load(const std::string&path){std::ifstream f(path,std::ios::binary);if(!f)throw std::runtime_error("load open");Orbit o;f>>o.n>>o.S>>o.maxv>>o.halt;char c;f.get(c);if(!f||c!='\n')throw std::runtime_error("load header");std::vector<unsigned char> data((std::istreambuf_iterator<char>(f)),{});if(data.empty())throw std::runtime_error("empty checkpoint");mpz_import(o.b.get_mpz_t(),data.size(),1,1,1,0,data.data());return o;}
int main(int argc,char**argv){if(argc==2&&std::string(argv[1])=="selftest"){selftest();return 0;}if(argc<2){std::cerr<<"usage: needle-packet limit [chunk] [base] [precision]\n";return 2;}U lim=std::stoul(argv[1]),chunk=argc>2?std::stoul(argv[2]):10000000,base=argc>3?std::stoul(argv[3]):64,prec=argc>4?std::stoul(argv[4]):4;if(!chunk||!base||prec<1||prec>16||lim>2000000000UL)throw std::runtime_error("parameters");Orbit o;if(argc>5 && std::string(argv[5])!="-")o=load(argv[5]);auto t0=std::chrono::steady_clock::now();U next=10000000;while(o.n<lim&&!o.halt){advance(o,lim,base,prec,chunk);if(o.n>=next||o.halt||o.n==lim){std::cout<<"n="<<o.n<<" bits="<<bits(o.b)<<" maxv="<<o.maxv<<" S="<<o.S<<" halt="<<(o.halt||val(o.b)+1==bits(o.b))<<" mod="<<mpz_fdiv_ui(o.b.get_mpz_t(),1000000007)<<" sha256="<<hash(o.b)<<" packets="<<stats.packets<<" direct="<<stats.direct<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()<<std::endl;next=(o.n/10000000+1)*10000000;if(argc>6)save(o,argv[6]);}}
}
