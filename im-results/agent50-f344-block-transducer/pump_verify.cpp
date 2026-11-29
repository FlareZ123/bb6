#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#include <cstdint>

// Independent primitive bit replay: no block transducer or macro assumptions.
int main(){
 const std::string code="1RB0RC0LA0LC1LD0RB1LE---1RF0LB1RA0RF";
 const std::string pre="CDDCD9CD8DD98DCD99D8D9CDCDDDD5996658666596730C332C332C30CCB2CCB32CCB2CC32C330CC32C30CCB2CCCB2C3332CC30CB32618619C30C30C33332C32CB2C30C30C30CC30C30C30C3330C330CC32CB2CC32C30C330CB0C30CCB2C330CB30CCB0CB0C30C30C330C30C3332C332C30CCB30CB2C30CC30C30CCC30C30C30CC30C30CCB2CC30619";
 const int off=100000;std::vector<unsigned char>a(2*off);
 for(size_t k=0;k<pre.size();++k){int v=std::stoi(pre.substr(k,1),nullptr,16);for(int o=0;o<4;++o)a[off-4*k-o]=(v>>(3-o))&1;}
 int q=3,h=off-4*29;
 const uint64_t begin=35699765,end=57912797;
 int h0=0,q0=0,minh=0,maxh=0;std::vector<unsigned char>w;
 for(uint64_t j=0;j<=end;++j){
   if(j==begin){
     h0=h;q0=q;minh=maxh=h;
     for(int z=h+4;z<(int)a.size();++z)assert(a[z]==0);
     for(int z=h-152;z<=h+3;++z)w.push_back(a[z]);
     std::string hex;for(int z=h+3;z>=h-152;z-=4){int v=0;for(int o=0;o<4;++o)v=2*v+a[z-o];hex+="0123456789ABCDEF"[v];}
     assert(q==1&&h-off==2365&&hex=="0259986619866586596659965930C330C338619");
     std::cout<<"begin "<<j<<" q "<<q<<" h "<<h-off<<" window "<<hex<<'\n';
   }
   if(j>=begin){minh=std::min(minh,h);maxh=std::max(maxh,h);}
   if(j==end){
     std::cout<<"end "<<j<<" q "<<q<<" h "<<h-off<<" min "<<minh-off<<" max "<<maxh-off<<" shift "<<h-h0<<" period "<<end-begin<<'\n';
     assert(q==q0&&h-h0==1540&&minh>=h0-152);
     for(int z=h+4;z<(int)a.size();++z)assert(a[z]==0);
     for(int i=0;i<(int)w.size();++i)assert(a[h-152+i]==w[i]);
     std::cout<<"pump verified with independent bit simulator\n";return 0;
   }
   int k=6*q+3*a[h];assert(code[k]!='-');a[h]=code[k]-'0';q=code[k+2]-'A';h+=code[k+1]=='R'?1:-1;
   assert(h>=0&&h<(int)a.size());
 }
}
