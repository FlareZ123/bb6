// Untrusted exhaustive cut discovery; each emitted witness requires Lean validation.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <fstream>
using namespace std;
using Table=array<int,12>;
struct Res{int typ,n,s,e,k,dir,b;};
int encode(char w,char r,char q){return (w-'0')*12+(r=='R')*6+(q-'A');}
string decode(int a){return a<0?"---":string(1,'0'+a/12)+char(a%12>=6?'R':'L')+char('A'+a%6);}
Table parse(string s){Table p;for(int i=0;i<12;i++)p[i]=s[3*i]=='-'?-1:encode(s[3*i],s[3*i+1],s[3*i+2]);return p;}
string show(Table const&p){string s;for(auto a:p)s+=decode(a);return s;}
int mask(Table const&p){int seen=1,todo=1;while(todo){int q=__builtin_ctz(todo);todo&=todo-1;for(int a=0;a<2;a++){int x=p[q*2+a];if(x<0)return 0;int d=1<<(x%6);todo|=d&~seen;seen|=d;}}return seen;}
template<int L,int W,int MAXPER> Res classify(Table const&p){
 using Tape=bitset<W>; constexpr int O=W/2;
 struct Cfg{int q,h;Tape t;};
 static const auto above=[](){array<Tape,W> a{};for(int i=W-1;i>=0;i--){if(i<W-1)a[i]=a[i+1];a[i].set(i);}return a;}();
 static const auto below=[](){array<Tape,W> a{};for(int i=0;i<W;i++){if(i)a[i]=a[i-1];a[i].set(i);}return a;}();
 Cfg c{0,O,{}};Cfg tr[L+1];int last[6]={-1,-1,-1,-1,-1,-1},prev[L+1];
 for(int n=0;n<=L;n++){
  int s=2*c.q+c.t[c.h];if(p[s]<0)return {1,n,s,0,0,0,0};
  int low=c.h,high=c.h,i=n-1;
  for(int j=last[c.q];j>=0 && n-j<=MAXPER;j=prev[j]){
   while(i>=j){low=min(low,tr[i].h);high=max(high,tr[i].h);i--;}
   int d=c.h-tr[j].h;
   if(d>=0 && ((tr[j].t^(c.t>>d))&above[low]).none())return {2,0,0,j,n-j,1,low-O};
   if(d<=0 && ((tr[j].t^(c.t<<(-d)))&below[high]).none())return {2,0,0,j,n-j,0,high-O};
  }
  if(n==L)break;
  tr[n]=c;prev[n]=last[c.q];last[c.q]=n;int x=p[s];c.t[c.h]=x/12;c.h+=(x%12>=6?1:-1);c.q=x%6;
 }
 return {0,0,0,0,0,0,0};
}
struct Node{Table p;int cut;Res a;};
vector<Node> v;
Res classifyAll(Table const&p) {
 if(int m=mask(p))return {3,m,0,0,0,0,0};
 auto a=classify<120,256,120>(p);
 if(!a.typ)a=classify<400,1024,128>(p);
 return a;
}
void shallow(Table p,int cut,int holes,int depth){
 auto a=classifyAll(p);
 if(a.typ==3||a.typ==2||(a.typ==1&&holes==1)){v.push_back({p,cut,a});return;}
 if(!a.typ||depth==0){v.push_back({p,cut,{0,0,0,0,0,0,0}});return;}
 a.typ=4;v.push_back({p,cut,a});
 for(int q=0;q<=min(cut,5);q++)for(int w=0;w<2;w++)for(int r=0;r<2;r++){
  p[a.s]=12*w+6*r+q;
  shallow(p,max(cut,q+1),holes-1,depth-1);
 }
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 auto p=parse("1RB---1RC---0RD---0LE---------------");
 shallow(p,5,8,stoi(argv[1]));
 ofstream out(argv[2]);array<uint64_t,6> cnt{};
 for(auto n:v){auto a=n.a;cnt[a.typ]++;out<<show(n.p)<<' '<<n.cut<<' '<<a.typ<<' '<<a.n<<' '<<a.s<<' '<<a.e<<' '<<a.k<<' '<<a.dir<<' '<<a.b<<'\n';}
 for(auto c:cnt)cerr<<c<<' ';cerr<<'\n';
}
