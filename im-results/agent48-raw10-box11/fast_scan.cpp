#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using U=boost::multiprecision::uint256_t;
using T=std::array<int,12>;
struct Key { U near; int q,cur; bool operator==(Key const& a)const{return q==a.q&&cur==a.cur&&near==a.near;} };
struct Hash { size_t operator()(Key const& x)const{return (static_cast<uint64_t>(x.near)*0x9e3779b97f4a7c15ULL) ^ static_cast<uint64_t>(x.near>>64) ^ (x.q*2+x.cur);}};
struct Hist {int x;U l,r;};
enum Kind {SPLIT,HALT,LAST,RAY,OPEN};
struct Witness {Kind kind; int a,b,c,d;};
Witness discover(T const& cs,int lim){
 U l=0,r=0;int cur=0,q=0,x=0;
 std::vector<Hist> hist;hist.reserve(lim+1);
 std::unordered_map<Key,std::vector<int>,Hash> seen[2];
 for(int n=0;n<=lim;n++){
  for(int side=1;side>=0;--side){
   auto &prev=seen[side][Key{side?r:l,q,cur}];
   for(auto it=prev.rbegin();it!=prev.rend();++it){
    int i=*it,px=hist[i].x;if((side&&x<px)||(!side&&x>px))continue;
    int edge=px;for(int j=i;j<n;++j)edge=side?std::min(edge,hist[j].x):std::max(edge,hist[j].x);
    int k=side?px-edge:edge-px;
    U diff=side?(l^hist[i].l):(r^hist[i].r);
    if((diff&((U(1)<<k)-1))==0)return{RAY,side,i,n-i,k};
   }
   prev.push_back(n);
  }
  int s=2*q+cur,v=cs[s];
  if(v==0)return{HALT,n,0,0,0};
  if(v==25)return std::count(cs.begin(),cs.end(),25)==1?Witness{LAST,n,0,0,0}:Witness{SPLIT,s,n,0,0};
  if(n==lim)break;
  hist.push_back({x,l,r});--v;q=v/4;int b=(v/2)%2;
  if(v%2){l=(l<<1)+b;cur=static_cast<int>(r&1);r>>=1;++x;}
  else{r=(r<<1)+b;cur=static_cast<int>(l&1);l>>=1;--x;}
 }
 return{OPEN,lim,0,0,0};
}
int main(int argc,char** argv){
 if(argc<3)return 2;int e=std::stoi(argv[1]),lim=std::stoi(argv[2]);if(lim>255||lim<0)return 2;
 for(int arg=3;arg<argc;arg++){
  int b=std::stoi(argv[arg]);auto start=std::chrono::steady_clock::now();
  std::vector<T> stack{{8,25,11,b,17,13,11,25,e,25,25,25}};
  uint64_t counts[5]={},mass[5]={};
  std::ofstream out("e"+std::to_string(e)+"b"+std::to_string(b)+".fast.json");out<<'[';bool first=true;
  while(!stack.empty()){
   T t=stack.back();stack.pop_back();Witness w=discover(t,lim);++counts[w.kind];
   if(w.kind==SPLIT){for(int v=24;v>=0;--v){T u=t;u[w.a]=v;stack.push_back(u);}continue;}
   uint64_t m=1;for(int v:t)if(v==25)m*=25;mass[w.kind]+=m;
   if(!first)out<<',';first=false;out<<"[[";for(int i=0;i<12;++i){if(i)out<<',';out<<t[i];}out<<"],[";
   if(w.kind==RAY)out<<"\"ray\","<<(w.a?"true":"false")<<','<<w.b<<','<<w.c<<','<<w.d;
   else out<<'"'<<(w.kind==HALT?"halt":w.kind==LAST?"last":"open")<<"\","<<w.a;
   out<<"]]";
  }
  out<<']';out.close();std::cout<<b<<" counts";for(auto v:counts)std::cout<<' '<<v;std::cout<<" mass";for(auto v:mass)std::cout<<' '<<v;std::cout<<" sec "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
 }
}
