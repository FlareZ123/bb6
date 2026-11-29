// Untrusted, parameterized first-hole discovery for retained Canonical38 parents.
// The side scanner is exact; this program proposes a cut only. Lean checks every witness.
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include "side_scan.hpp"
using namespace std;
using Table = array<int,12>;
using Res = side_scan::Result;
side_scan::Scanner scanner;
int limit = 500;
array<uint64_t,5> counts{};
array<uint64_t,5> masses{};
int encode(char w,char r,char q){return (w-'0')*12+(r=='R')*6+(q-'A');}
string decode(int a){return a<0?"---":string(1,char('0'+a/12))+char(a%12>=6?'R':'L')+char('A'+a%6);}
Table parse(string s){
 string compact;
 for(char c:s)if(c!='_'&&!isspace(static_cast<unsigned char>(c)))compact+=c;
 if(compact.size()!=36)throw runtime_error("parent table must contain exactly 12 three-character slots");
 Table p{};
 for(int i=0;i<12;i++){string slot=compact.substr(3*i,3);p[i]=slot=="---"?-1:encode(slot[0],slot[1],slot[2]);}
 return p;
}
string show(const Table&p){string s;for(int a:p)s+=decode(a);return s;}
int mask(const Table&p){
 int seen=1,todo=1;
 while(todo){int q=__builtin_ctz(static_cast<unsigned>(todo));todo&=todo-1;
  for(int a=0;a<2;a++){int x=p[q*2+a];if(x<0)return 0;int d=1<<(x%6);todo|=d&~seen;seen|=d;}}
 return seen;
}
uint64_t pow25(int n){uint64_t p=1;while(n--)p*=25;return p;}
ofstream out,open_out;
void emit(const Table&p,int cut,Res a,int holes,uint64_t mult){
 counts[a.typ]++;
 if(a.typ==4)masses[4]+=mult*pow25(holes-1);else masses[a.typ]+=mult*pow25(holes);
 out<<show(p)<<' '<<cut<<' '<<a.typ<<' '<<a.n<<' '<<a.s<<' '<<a.e<<' '<<a.k<<' '<<a.dir<<' '<<a.b<<'\n';
 if(a.typ==0)open_out<<show(p)<<'\n';
}
void build(Table p,int cut,int holes,int depth,uint64_t mult){
 if(int m=mask(p)){emit(p,cut,{3,m,0,0,0,0,0},holes,mult);return;}
 Res a=scanner.run(p,limit);
 if(a.typ==2){emit(p,cut,a,holes,mult);return;}
 if(a.typ==0||depth==0){emit(p,cut,{0,0,0,0,0,0,0},holes,mult);return;}
 if(holes==1){emit(p,cut,a,holes,mult);return;}
 a.typ=4;emit(p,cut,a,holes,mult);
 for(int q=0;q<=min(cut,5);q++)for(int w=0;w<2;w++)for(int r=0;r<2;r++){
  p[a.s]=12*w+6*r+q;
  build(p,max(cut,q+1),holes-1,depth-1,mult*(q==cut?uint64_t(6-cut):uint64_t(1)));
 }
}
int main(int argc,char**argv){
 if(argc!=6){cerr<<"usage: discover TABLE CUT LIMIT DEPTH PREFIX\n";return 2;}
 try{
  Table p=parse(argv[1]);int cut=stoi(argv[2]);limit=stoi(argv[3]);int depth=stoi(argv[4]);string prefix=argv[5];
  int holes=count(p.begin(),p.end(),-1);
  if(cut<1||cut>5||limit<1||depth<0||holes<1)throw runtime_error("invalid cut, limit, depth, or hole count");
  out.open(prefix+".tsv");open_out.open(prefix+".open");
  if(!out||!open_out)throw runtime_error("cannot open output files");
  build(p,cut,holes,depth,1);out.close();open_out.close();
  cout<<"parent "<<show(p)<<"\ncut "<<cut<<" holes "<<holes<<"\ncounts";
  for(auto x:counts)cout<<' '<<x;cout<<"\nmasses";for(auto x:masses)cout<<' '<<x;cout<<"\n";
 }catch(const exception&e){cerr<<"discovery error: "<<e.what()<<"\n";return 1;}
 return 0;
}
