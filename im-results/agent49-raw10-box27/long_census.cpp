// Untrusted arbitrary-precision first-query/cycle discovery accelerator.
#include <array>
#include <vector>
#include <deque>
#include <unordered_map>
#include <boost/multiprecision/cpp_int.hpp>
#include <boost/functional/hash.hpp>
#include <iostream>
#include <sstream>
#include <string>
#include <algorithm>
using namespace std;
using Z=boost::multiprecision::cpp_int;
using Row=array<int,12>;
struct C{int q,h;Z l,r;};
struct Key{
 int q;Z l,r;
 bool operator==(const Key& k)const{return q==k.q&&l==k.l&&r==k.r;}
};
struct KH{
 size_t operator()(const Key& k)const{
   size_t z=hash<int>{}(k.q);
   boost::hash_combine(z,boost::multiprecision::hash_value(k.l));
   boost::hash_combine(z,boost::multiprecision::hash_value(k.r));return z;
 }
};
struct R{string tag;int i=0,t=0,j=0;};
R sim(const Row&a,int N,int window){
 int q=0,h=0;Z l=0,r=0;
 vector<C> hist;hist.reserve(N+1);
 unordered_map<Key,int,KH> seen;
 deque<int> byq[6];
 for(int t=0;t<=N;t++){
   int i=q*2+int(l&1),v=a[i];
   if(v<0)return {count(a.begin(),a.end(),-1)==1&&count(a.begin(),a.end(),0)==0?"last":"hole",i,t};
   if(v==0)return {"halt",i,t};
   Key key{q,l,r};auto it=seen.find(key);
   if(it!=seen.end())return {"cycle",0,t,it->second};
   seen.emplace(move(key),t);
   if(t&&t%4==0){
     int lo=h,hi=h,prev=t;
     for(auto jt=byq[q].rbegin();jt!=byq[q].rend();++jt){
       int j=*jt;
       if(t-j>4*window)break;
       for(int k=prev-1;k>=j;k--){lo=min(lo,hist[k].h);hi=max(hi,hist[k].h);}
       prev=j;
       const auto &c=hist[j];
       if(h>=c.h&&r==c.r&&((l^c.l)&((Z(1)<<(c.h-lo+1))-1))==0)return {"cycle",0,t,j};
       if(h<=c.h&&l==c.l&&((r^c.r)&((Z(1)<<(hi-c.h))-1))==0)return {"cycle",0,t,j};
     }
   }
   hist.push_back({q,h,l,r});
   byq[q].push_back(t);if(int(byq[q].size())>window)byq[q].pop_front();
   int n=v-1,w=(n>>1)&1;q=n>>2;
   if(n&1){l=((l>>1)<<2)|(w<<1)|(r&1);r>>=1;h++;}
   else{l>>=1;r=(r<<1)|w;h--;}
 }
 return {"timeout",0,N};
}
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):2000,window=argc>2?atoi(argv[2]):64;
 if(N<0||window<1)return 2;
 string line;long long n=0,solved=0;
 while(getline(cin,line)){
   if(line.empty()||line[0]=='#')continue;
   replace(line.begin(),line.end(),',',' ');
   istringstream in(line);Row r;
   for(int &x:r)if(!(in>>x)||x< -1||x>24)return 2;
   n++;
   auto z=sim(r,N,window);
   ostream &o=z.tag=="timeout"?cerr:cout;
   for(int i=0;i<12;i++)o<<(i?",":"")<<r[i];
   if(z.tag!="timeout"){o<<'\t'<<z.tag<<'\t'<<z.i<<','<<z.t<<','<<z.j;solved++;}
   o<<'\n';
 }
 cerr<<"# total "<<n<<" resolved "<<solved<<" unresolved "<<n-solved<<'\n';
}
