#include <iostream>
#include <vector>
#include <set>
#include <string>
#include <cassert>
using namespace std;
int main(){
 const string table="1RB0RC0LA0LC1LD0RB1LE---1RF0LB1RA0RF";
 const long long limit=251499091;
 vector<unsigned char> a(8192); set<int> ones; int h=2048,q=0;
 for(long long t=0;t<=limit;++t){
   if(q==1 && !ones.empty() && h>*ones.rbegin() && a[h]==0){
     int lo=*ones.begin();
     for(int m=0;m<=1;++m){
       int top=h+m; string w;
       for(int x=top;x>=lo-4;x-=4){
         int b=0;for(int o=0;o<4;++o)b=2*b+a[x-o];
         w+="0123456789ABCDEF"[b];
       }
       if(m==1 && w.rfind("330",0)!=0)continue;
       size_t i=3*m;while(i<w.size() && w[i]=='6')++i;
       if(i==size_t(3*m)||i>=w.size()||w[i]>='8')continue;
       cout<<t<<" "<<h-2048<<" "<<m<<" "<<i-3*m<<" "<<w.substr(i)<<"\n";
     }
   }
   if(t==limit)break;
   int k=6*q+3*a[h];assert(table[k]!='-');
   int b=table[k]-'0';if(b!=a[h]){if(b)ones.insert(h);else ones.erase(h);a[h]=b;}
   q=table[k+2]-'A';h+=table[k+1]=='R'?1:-1;
   assert(h>=8 && h<(int)a.size()-8);
 }
}
