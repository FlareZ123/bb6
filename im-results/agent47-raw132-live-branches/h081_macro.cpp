#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <string>
#include <vector>
using U=uint64_t;using W=__uint128_t;
std::string dec(W n){if(!n)return "0";std::string s;while(n){s.push_back('0'+n%10);n/=10;}std::reverse(s.begin(),s.end());return s;}
struct Stack{
 std::deque<std::pair<U,U>> d; // value,count; nearest first. implicit infinite zeros
 U size=0;
 U pop(){if(d.empty())return 0;auto v=d.front().first;if(!--d.front().second)d.pop_front();--size;return v;}
 void push(U v,U n=1){if(!n||(!v&&d.empty()))return;if(!d.empty()&&d.front().first==v)d.front().second+=n;else d.emplace_front(v,n);size+=n;}
 U at(U idx)const{for(auto [v,n]:d){if(idx<n)return v;idx-=n;}return 0;}
};
int main(int argc,char**argv){const U N=argc>1?strtoull(argv[1],nullptr,10):100000000;Stack L;L.push(1);std::deque<U>R;unsigned g=0;W steps=1;U maxL=0,maxR=0,maxN=0,maxJ=0,maxA=0,maxReset=0;U phase[4]={};for(U s=0;s<N;s++){
  phase[g]++;U a=L.pop();maxA=std::max(maxA,a);
  if(g==0||g==3){U j=L.pop();maxJ=std::max(maxJ,j);if(j+1+(a==0)>3){std::cout<<"grammar failure "<<s<<" primitive "<<dec(steps)<<" g="<<g<<" a="<<a<<" j="<<j<<"\n";return 1;}steps+=8+W(a)+j;if(g==0){assert(R.empty());R.push_front(3);}else{assert(!R.empty());R.front()+=3;}if(a)R.push_front(a);g=j+1+(a==0);}
  else if(g==2){assert(!R.empty());U n=R.front();R.pop_front();steps+=W(5)*n;L.push(a+n);g=R.empty()?0:3;}
  else {assert(g==1&&!R.empty());U n=R.front();R.pop_front();maxN=std::max(maxN,n);if(n%2==0){steps+=W(3)*n-1;L.push(a+1);L.push(1,n/2-1);L.push(0,2);g=R.empty()?0:1;}else if(R.empty()){steps+=W(3)*n+1;L.push(a+1);L.push(1,n/2);L.push(0);L.push(1);g=0;}else{U m=R.front();R.pop_front();if(m<2){std::cout<<"second-run grammar failure "<<s<<" "<<dec(steps)<<"\n";return 2;}steps+=W(3)*n+3+W(5)*(m-1);L.push(a+1);L.push(1,n/2);L.push(m-1);g=R.empty()?0:3;}}
  maxL=std::max(maxL,L.size);maxR=std::max(maxR,U(R.size()));maxReset=std::max(maxReset,U(L.d.size()));
  if((s+1)%10000000==0||s+1==N)std::cout<<"macros="<<s+1<<" primitive="<<dec(steps)<<" L="<<L.size<<" Lruns="<<L.d.size()<<" R="<<R.size()<<" maxL="<<maxL<<" maxR="<<maxR<<" maxN="<<maxN<<" maxJ="<<maxJ<<" maxA="<<maxA<<" maxLruns="<<maxReset<<" phases="<<phase[0]<<","<<phase[1]<<","<<phase[2]<<","<<phase[3]<<"\n"<<std::flush;
 }
}
