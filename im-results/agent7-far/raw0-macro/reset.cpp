// Exact primitive reset runner. Input tape blocks are head-to-left, MSB first.
// Compile with g++ -O3 -std=c++17 reset.cpp -o reset.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using boost::multiprecision::cpp_int;
using Word=vector<uint8_t>;
constexpr char HEX[]="0123456789ABCDEF";
constexpr char TABLE[]="1RB0RC0LA0LC1LD0RB1LE---1RF0LB1RA0RF";

struct Tape {
 vector<uint8_t> a;
 int64_t zero,lo,hi;
 explicit Tape(const Word& w,int64_t front):a(max<size_t>(1<<20,w.size()*16+1024)),zero(a.size()/2-front),lo(front-4*int64_t(w.size())+1),hi(front){
  for(size_t i=0;i<w.size();i++)for(int o=0;o<4;o++)set(front-4*int64_t(i)-o,(w[i]>>(3-o))&1);
 }
 void grow(int64_t x){
  if(x+zero>=0&&x+zero<int64_t(a.size()))return;
  int64_t old=zero;size_t n=a.size()*2;
  while(x+int64_t(n/2)-hi<0||x+int64_t(n/2)-hi>=int64_t(n))n*=2;
  zero=int64_t(n/2)-hi;vector<uint8_t>b(n);
  for(size_t i=0;i<a.size();i++){
   auto j=int64_t(i)-old+zero;
   if(j>=0&&j<int64_t(n))b[j]=a[i];
   else if(a[i])throw runtime_error("tape realloc lost nonzero cell");
  }
  a.swap(b);
 }
 int get(int64_t x)const{auto i=x+zero;return i>=0&&i<int64_t(a.size())?a[i]:0;}
 void set(int64_t x,int v){grow(x);a[x+zero]=v;lo=min(lo,x);hi=max(hi,x);}
};

int main(int argc,char**argv){
 if(argc!=6)throw runtime_error("usage: reset WORD Q HEAD FRONT TIME");
 Word w;
 for(char c:string(argv[1])){
  auto p=find(HEX,HEX+16,c);if(p==HEX+16)throw runtime_error("bad hex word");w.push_back(p-HEX);
 }
 int q=argv[2][0]-'A';int64_t h=stoll(argv[3]),front=stoll(argv[4]);
 cpp_int time(argv[5]);Tape tape(w,front);
 constexpr uint64_t limit=10000000000ULL;
 for(uint64_t dt=0;dt<=limit;dt++){
  if(q==1&&h>=tape.hi&&tape.get(h)==0){
   unsigned n=0;
   while(tape.get(h-4*int64_t(n))==0&&tape.get(h-4*int64_t(n)-1)==1&&tape.get(h-4*int64_t(n)-2)==1&&tape.get(h-4*int64_t(n)-3)==0)n++;
   if(n&&tape.get(h-4*int64_t(n))==0){
    Word s;
    for(int64_t x=h-4*int64_t(n);x>=tape.lo;x-=4){
     int b=0;for(int o=0;o<4;o++)b=(b<<1)|tape.get(x-o);s.push_back(b);
    }
    if(s.empty())s.push_back(0);while(s.size()>1&&s.back()==0)s.pop_back();
    for(auto b:s)cout<<HEX[b];
    cout<<' '<<n<<' '<<h<<' '<<time+dt<<'\n';return 0;
   }
  }
  int i=3*(2*q+tape.get(h));
  if(TABLE[i]=='-'){cerr<<"D1 queried at "<<time+dt<<" head "<<h<<'\n';return 1;}
  tape.set(h,TABLE[i]-'0');h+=TABLE[i+1]=='R'?1:-1;q=TABLE[i+2]-'A';
  tape.lo=min(tape.lo,h);tape.hi=max(tape.hi,h);
 }
 throw runtime_error("reset step limit");
}
