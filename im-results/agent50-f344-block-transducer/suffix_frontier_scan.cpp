// Literal finite replay plus complete mode-A/B frontier extraction.
// Input and endpoint format: width head state steps physical-low-to-high bits.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
int main(int argc,char**argv){
  if(argc!=3)throw runtime_error("usage: suffix_frontier_scan INPUT ENDPOINT");
  const string table="1RB0RC0LA0LC1LD0RB1LE---1RF0LB1RA0RF";
  int width,h,q;long long limit;string bits;
  ifstream f(argv[1]);
  if(!(f>>width>>h>>q>>limit>>bits)||width<=0||h<0||h>=width||q<0||q>=6||limit<=0||bits.size()!=size_t(width))throw runtime_error("bad input");
  vector<unsigned char> a(width);set<int> ones;
  for(int i=0;i<width;++i){if(bits[i]!='0'&&bits[i]!='1')throw runtime_error("bad bit");a[i]=bits[i]-'0';if(a[i])ones.insert(i);}
  const int origin=h;int loHead=h,hiHead=h;
  auto get=[&](int i)->int{return i>=0&&i<width?a[i]:0;};
  for(long long t=0;t<=limit;++t){
    if(q==1&&!ones.empty()&&h>*ones.rbegin()&&!a[h]){
      int lo=*ones.begin();
      for(int m=0;m<=1;++m){
        int top=h+m;string w;
        for(int x=top;x>=lo-4;x-=4){int b=0;for(int o=0;o<4;++o)b=2*b+get(x-o);w+="0123456789ABCDEF"[b];}
        if(m==1&&w.rfind("330",0)!=0)continue;
        size_t i=3*m;while(i<w.size()&&w[i]=='6')++i;
        if(i==size_t(3*m)||i>=w.size()||w[i]>='8')continue;
        cout<<t<<' '<<h-origin<<' '<<m<<' '<<i-3*m<<' '<<w.substr(i)<<'\n';
      }
    }
    if(t==limit)break;
    int k=6*q+3*a[h];if(table[k]=='-')throw runtime_error("undefined transition");
    int b=table[k]-'0';if(b!=a[h]){if(b)ones.insert(h);else ones.erase(h);a[h]=b;}
    q=table[k+2]-'A';h+=table[k+1]=='R'?1:-1;
    if(h<0||h>=width)throw runtime_error("window escape");
    loHead=min(loHead,h);hiHead=max(hiHead,h);
  }
  ofstream out(argv[2]);if(!out)throw runtime_error("cannot write endpoint");
  out<<width<<' '<<h<<' '<<q<<' '<<limit<<' ';for(int b:a)out<<b;out<<'\n';
  cerr<<"end: q="<<q<<" head="<<h<<" minHead="<<loHead<<" maxHead="<<hiHead<<" ones="<<ones.size()<<'\n';
}
