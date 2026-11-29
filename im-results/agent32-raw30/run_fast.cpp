// Untrusted accelerator for symmetric run/block candidate selection.
// All successful parameters are replayed by the original Python generator.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <string>
using namespace std;using U=uint64_t;
struct Param {int kind,k,width,t,m,align;};
struct DFA {
 Param p;vector<U> key{0};unordered_map<U,int> idx{{0,0}};vector<array<int,2>> tr{{-1,-1}};
 explicit DFA(Param p):p(p){}
 int push(int i,int b){int r=tr[i][b];if(r>=0)return r;U st=key[i];if(i==0&&b==0)return tr[i][b]=0;
  U runs=st>>9;int phase=(st>>6)&7,partial=st&63;if(i==0)phase=p.align;partial=2*partial+b;phase++;
  if(phase==p.width){int top=runs&511;int n=top&7;if(n&&int(top>>3)==partial){int nn=n<p.t+p.m-1?n+1:p.t;runs=(runs&~U(7))|nn;}else{runs=((runs<<9)|(partial<<3)|1)&((U(1)<<(9*p.k))-1);}phase=partial=0;}
  st=(runs<<9)|(phase<<6)|partial;auto [it,added]=idx.emplace(st,key.size());r=it->second;if(added){key.push_back(st);tr.push_back({-1,-1});}tr[i][b]=r;return r;
 }
};
struct Saturate{
 array<int,12> tr;DFA l,r;array<unordered_map<int,vector<U>>,2> edge,wait;unordered_set<U> seen;vector<U> todo;bool fail=false;int cap;
 Saturate(const string&s,Param p,int cap):l(p),r(p),cap(cap){for(int j=0;j<12;j++)tr[j]=s[3*j]=='-'?-1:12*(s[3*j]-'0')+6*(s[3*j+1]=='R')+s[3*j+2]-'A';edge[0][0].push_back(0);edge[1][0].push_back(0);add(0,0,0,0);}
 void add(int q,int a,int x,int y){if(fail)return;U st=(U(q*2+a)<<48)|(U(x)<<24)|y;if(!seen.insert(st).second)return;if(tr[2*q+a]<0||int(seen.size())>cap){fail=true;return;}todo.push_back(st);}
 void pop(U s,U e){int a=s>>48,x=(s>>24)&0xffffff,y=s&0xffffff,m=tr[a],q=m%6,w=m/12,b=e&1,d=e>>1;if(m%12>=6)add(q,b,l.push(x,w),d);else add(q,b,d,r.push(y,w));}
 bool check(){for(size_t i=0;i<todo.size()&&!fail;i++){U s=todo[i];int a=s>>48,x=(s>>24)&0xffffff,y=s&0xffffff,m=tr[a],w=m/12,side=m%12>=6;int old=side?x:y,dest=side?l.push(x,w):r.push(y,w);U e=U(old)*2+w;auto &es=edge[1-side][dest];if(find(es.begin(),es.end(),e)==es.end()){es.push_back(e);auto it=wait[1-side].find(dest);if(it!=wait[1-side].end())for(U s2:it->second){pop(s2,e);if(fail)break;}}if(fail)break;int p=side?y:x;wait[side][p].push_back(s);auto it=edge[side].find(p);if(it!=edge[side].end())for(U e2:it->second){pop(s,e2);if(fail)break;}}return !fail;}
};
vector<Param> params(){vector<Param> out;for(int k=1;k<=4;k++)for(int t=1;t<=3;t++)for(int m=1;m<=4;m++)out.push_back({0,k,1,t,m,0});for(int k=1;k<=2;k++)for(int w=2;w<=6;w++)for(int t=1;t<=3;t++)for(int m=1;m<=3;m++)for(int a=0;a<w;a++)out.push_back({1,k,w,t,m,a});auto key=[](Param p){return p.kind==0?tuple(p.k*p.t*(p.t+p.m),5,p.k,p.t,p.t,p.m,p.m):tuple(p.k*p.width*(p.t+p.m),5,p.k,p.width,p.t,p.m,p.align);};stable_sort(out.begin(),out.end(),[&](Param a,Param b){return key(a)<key(b);});return out;}
int main(int argc,char**argv){int cap=argc>1?stoi(argv[1]):3000;auto ps=params();string s;int id=0;while(cin>>s){++id;bool solved=false;for(auto p:ps){Saturate a(s,p,cap);if(a.check()){cout<<id<<' '<<(p.kind?"block":"run")<<' '<<p.k<<' ';if(p.kind)cout<<p.width<<' '<<p.t<<' '<<p.m<<' '<<p.align;else cout<<p.t<<' '<<p.t<<' '<<p.m<<' '<<p.m;cout<<' '<<a.seen.size()<<'\n';solved=true;break;}}if(!solved)cerr<<id<<' '<<s<<'\n';}}
