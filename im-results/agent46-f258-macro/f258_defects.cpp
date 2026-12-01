// Exact normalized-tape defect acceleration of F258. No random assumptions.
#include <map>
#include <iostream>
#include <vector>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <algorithm>
using I=int64_t;using U=uint64_t;
struct Tape {
 I L=-3,R=0;std::map<I,bool> d{{-3,0}}; // w[-3..-1]=001; outside left=1,right=0.
 bool bit(I i)const{if(i<L)return 1;if(i>=R)return 0;auto it=d.lower_bound(i);if(it==d.end())return (R-i)&1;return it->second^((it->first-i)&1);}
 I nextDefect(I i)const{if(i<L-1)return i;if(i>=R)return i;auto it=d.lower_bound(i);return it==d.end()?R:it->first;}
 I prevDefect(I i)const{if(i<L-1)return i;if(i>=R)return i;auto it=d.upper_bound(i);return it==d.begin()?L-2:std::prev(it)->first;}
 void flip(I i){bool a=bit(i-1),b=!bit(i),c=bit(i+1);if(i<L){for(I x=i-1;x<L-1;++x)d.emplace(x,1);L=i;}if(i>=R){for(I x=R;x<=i;++x)d.emplace(x,0);R=i+1;}if(a==b)d[i-1]=a;else d.erase(i-1);if(b==c)d[i]=b;else d.erase(i);}
};
struct Machine{
 Tape t;I h=0;bool E=1;U n=0,cost=4;std::array<U,9> cnt{};U bulk=0,events=0;
 bool step(U maxN,bool accelerate){
  if(accelerate){
   if(!E){
    if(h<t.L){U k=std::min<U>(t.L-h,maxN-n);h+=k;n+=k;cost+=k;cnt[0]+=k;bulk++;return true;}
    I j=t.nextDefect(h);U k=std::min<U>((j-h+1)/4,(maxN-n)/2);
    if(k){h+=4*k;n+=2*k;cost+=4*k;cnt[0]+=k;cnt[1]+=k;bulk++;return true;}
   }else if(t.bit(h-1)){
    I j=t.prevDefect(h-2);I z=(h-j-2)/2;U k=std::min<U>(z>0?z:0,maxN-n);
    if(k){h-=2*k;n+=k;cost+=4*k;cnt[7]+=k;bulk++;return true;}
   }
  }
  int i=-1;
  if(!E){
   if(t.bit(h)){h++;cost+=1;i=0;}
   else if(t.bit(h+1)){
    if(!t.bit(h+2)){h+=3;cost+=3;i=1;}
    else{t.flip(h+2);h+=2;cost+=5;E=1;i=2;}
   }else if(t.bit(h+2)){h+=2;cost+=3;E=1;i=3;}
   else if(t.bit(h+3)){return false;}
   else{t.flip(h+2);h+=3;cost+=4;E=1;i=4;}
  }else{
   if(!t.bit(h-1)){t.flip(h-1);h--;cost+=1;i=5;}
   else if(!t.bit(h-2)){
    if(!t.bit(h-3)){t.flip(h-3);h-=3;cost+=3;i=6;}
    else{h-=2;cost+=4;i=7;}
   }else{t.flip(h-2);h--;cost+=2;E=0;i=8;}
  }
  assert(i>=0);n++;cnt[i]++;events++;return true;
 }
 void print()const{
  std::cout<<"macro="<<n<<" primitive="<<cost<<" head="<<h<<" mode="<<(E?'E':'A')<<" span="<<t.L<<":"<<t.R<<" defects="<<t.d.size()<<" bulk="<<bulk<<" events="<<events<<" counts=";for(auto x:cnt)std::cout<<x<<",";std::cout<<"\n";
  if(t.R-t.L<10000){std::cout<<"w=";for(I i=t.L;i<t.R;i++)std::cout<<t.bit(i);std::cout<<"\n";}
 }
};
int main(int argc,char**argv){U N=argc>1?std::strtoull(argv[1],nullptr,10):1000000;bool acc=argc<3||std::string(argv[2])!="plain";Machine m;auto st=std::chrono::steady_clock::now();while(m.n<N){if(!m.step(N,acc)){std::cout<<"DANGER\n";break;}}m.print();std::cout<<"seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-st).count()<<"\n";}
