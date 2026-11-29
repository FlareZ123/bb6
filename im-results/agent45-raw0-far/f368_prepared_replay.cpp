// Independent primitive-table replay of the F368 nested-marker obstruction.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
const int wr[12]={1,0,0,0,0,0,1,0,0,1,1,1};
const int dr[12]={1,1,-1,1,-1,1,-1,0,-1,-1,-1,-1};
const int ns[12]={1,2,0,0,3,0,4,-1,5,1,0,3};
const int base=1<<19, cap=1<<20;
struct TM {
 vector<uint8_t> tape=vector<uint8_t>(cap);
 int h=base,q=0;
 uint64_t n=0;
 bool step(){
   assert(h>=0 && h<cap && q>=0 && q<6);
   int i=2*q+tape[h];
   if(ns[i]<0)return false;
   tape[h]=wr[i];h+=dr[i];q=ns[i];n++;return true;
 }
 string left() const {
   int l=0;while(l<h&&!tape[l])++l;
   string s;for(int i=h-1;i>=l;--i)s+=char('0'+tape[i]);
   return s;
 }
 void setleft(const string&s){
   assert(s.size()<=static_cast<size_t>(h));
   for(size_t i=0;i<s.size();++i)tape[h-1-i]=s[i]=='1';
 }
};
int main(){
 const int k=4666; const string U="010101",V="010001";
 TM a;
 while(!(a.q==0&&a.h==base+k)){
   if(!a.step()||a.n>=2000000000ULL){cerr<<"early halt or limit\n";return 1;}
 }
 assert(none_of(a.tape.begin()+a.h,a.tape.end(),[](uint8_t b){return b!=0;}));
 string s=a.left(),w;size_t i=0;
 while(s.compare(i,6,U)==0||s.compare(i,6,V)==0){
   w+=s.compare(i,6,V)==0?'1':'0';i+=6;
 }
 string suffix=s.substr(i);
 cout<<"blank returns="<<k<<" ordinary="<<a.n<<" blocks="<<w.size()
     <<" suffix="<<suffix<<" head="<<a.h-base<<endl;
 // (1+z)^k over F2: coefficient at z^j is 1 iff j is a submask of k.
 string prep;
 for(int j=k-1;j>=0;--j)prep+=((j&k)==j)?V:U;
 prep+="0101";
 TM b;b.setleft(prep);
 while(b.n<2000000000ULL&&b.step()){}
 cout<<"prepared valuation="<<k<<" ordinary="<<b.n<<" q="<<b.q
     <<" bit="<<int(b.tape[b.h])<<" head="<<b.h-base
     <<" halted="<<(b.q==3&&b.tape[b.h]==1)<<endl;
 return !(a.n==294875872ULL && w.size()==4479 &&
   suffix=="01011010001010001010001010001010001010001010110101" &&
   b.n==1193577562ULL && b.q==3&&b.tape[b.h]==1);
}
