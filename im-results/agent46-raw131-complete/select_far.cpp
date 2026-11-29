#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <fstream>
#include <set>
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
using U=uint64_t;
struct Far {int n,ref;vector<int> d;vector<U> rows;U z;};
vector<vector<vector<int>>> dfas(7);
void genDfa(int n,vector<int>&d,int mx){
 if(int(d.size())==2*n){if(mx==n-1)dfas[n].push_back(d);return;}
 if(int(d.size())/2>mx)return;
 for(int x=0;x<=min(mx+1,n-1);x++){d.push_back(x);genDfa(n,d,max(mx,x));d.pop_back();}
}
U zero(const vector<U>&r,int N){U z=U(1)<<(N-1);for(;;){U zz=z;for(int i=0;i<N;i++)if(r[i]&z)zz|=U(1)<<i;if(zz==z)return z;z=zz;}}
bool farTry(Table p,int n,const vector<int>&d,int ref,Far&out){
 int N=6*n+1;U halt=U(1)<<(N-1);vector<U> rows(2*N);rows[N-1]=rows[2*N-1]=halt;
 struct R{int dst,src,off;};vector<R>rules;
 for(int l=0;l<n;l++)for(int q=0;q<6;q++)for(int a=0;a<2;a++){
  int x=p[2*q+a],dst=a*N+6*l+q;
  if(x<0){rows[dst]=halt;continue;}int w=x/12,dir=(x%12>=6)^ref,nq=x%6;
  if(dir)rows[dst]=U(1)<<(6*d[2*l+w]+nq);
  else for(int j=0;j<n;j++)for(int b=0;b<2;b++)if(d[2*j+b]==l)rules.push_back({dst,b*N+6*j+nq,w*N});
 }
 for(;;){U z=zero(rows,N);if(z&1)return false;bool change=false;
  for(auto r:rules){U m=rows[r.src],old=rows[r.dst],v=old;while(m){int i=__builtin_ctzll(m);m&=m-1;v|=rows[r.off+i];}if(v!=old){rows[r.dst]=v;change=true;}}
  if(!change){out={n,ref,d,rows,z};return true;}
 }
}
int farmax=4;long long fartested=0,farhits=0;vector<Far> fcert;
bool farSearch(Table p,Far&out){
 for(int n=1;n<=farmax;n++)for(int ref=0;ref<2;ref++)for(auto&d:dfas[n]){fartested++;if(farTry(p,n,d,ref,out)){farhits++;return true;}}
 return false;
}
int cap,nn,fail;
long long total=0;
vector<Node> cert;
// Completeness search is intentionally abort-on-first-unknown. A success
// emits every ordinary branch and a replayable cycle/last-hole/state witness.
bool complete(Table p,int holes){
 nn++;total++;if(nn>cap){fail=2;return false;}
 auto a=classifyAll(p);
 if(a.typ==2||a.typ==3||(a.typ==1&&holes==1)){cert.push_back({p,6,a});return true;}
 if(!a.typ){Far f;if(farSearch(p,f)){a.typ=5;a.n=fcert.size();fcert.push_back(move(f));cert.push_back({p,6,a});return true;}fail=1;return false;}
 a.typ=4;cert.push_back({p,6,a});
 for(int q=0;q<6;q++)for(int w=0;w<2;w++)for(int r=0;r<2;r++){
  p[a.s]=12*w+6*r+q;
  if(!complete(p,holes-1))return false;
 }
 return true;
}
int main(int argc,char**argv){
 cap=stoi(argv[1]);if(argc>4)farmax=stoi(argv[4]);for(int n=1;n<=farmax;n++){vector<int>d{0};genDfa(n,d,0);}int start=argc>2?stoi(argv[2]):0,end=argc>3?stoi(argv[3]):100000;
 shallow(parse("1RB---1RC---0RD---0LE---------------"),5,8,3);
 set<string>far;ifstream f("far-tables.txt");for(string s;f>>s;)far.insert(s);
 int i=-1,hits=0,failed=0,limited=0;long long nodes=0;
 for(auto node:v){if(node.a.typ||far.count(show(node.p)))continue;i++;if(i<start||i>=end)continue;
  nn=0;cert.clear();fcert.clear();if(complete(node.p,5)){
   hits++;nodes+=cert.size();cout<<"HIT "<<i<<' '<<show(node.p)<<' '<<cert.size()<<'\n';
   for(auto n:cert){auto a=n.a;cout<<show(n.p)<<' '<<n.cut<<' '<<a.typ<<' '<<a.n<<' '<<a.s<<' '<<a.e<<' '<<a.k<<' '<<a.dir<<' '<<a.b; if(a.typ==5){auto&f=fcert[a.n];cout<<' '<<f.ref<<' '<<f.n;for(auto x:f.d)cout<<' '<<x;for(auto x:f.rows)cout<<' '<<x;cout<<' '<<f.z;}cout<<'\n';}cout<<flush;
  }else{if(fail==1)failed++;else limited++;}
  if(i%100==0)cerr<<"root "<<i<<" hits "<<hits<<" failed "<<failed<<" limited "<<limited<<" total "<<total<<" hitnodes "<<nodes<<" farhits "<<farhits<<" fartested "<<fartested<<'\n';
 }
 cerr<<"FINAL roots "<<i+1<<" hits "<<hits<<" failed "<<failed<<" limited "<<limited<<" total "<<total<<" hitnodes "<<nodes<<" farhits "<<farhits<<" fartested "<<fartested<<'\n';
}
