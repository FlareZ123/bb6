#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
struct Spec {int w,n,cap,mod; int kind;}; // 0 gram, 1 bit RLE, 2 block RLE
struct Context {string str; array<int,2> to{-1,-1}; vector<int> incoming; vector<pair<uint64_t,int>> wait;};
struct Side {vector<Context> a; unordered_map<string,int> id;};
struct Answer {int states,left,right;};
static inline uint64_t pack(int q,int b,int l,int r){return ((uint64_t)q<<33)|((uint64_t)b<<32)|((uint64_t)l<<16)|r;}
static inline int qOf(uint64_t x){return x>>33;} static inline int bOf(uint64_t x){return (x>>32)&1;} static inline int lOf(uint64_t x){return (x>>16)&65535;} static inline int rOf(uint64_t x){return x&65535;}
string initial(Spec s){if(s.kind==0)return string(2,0);if(s.kind==1)return string(2,0);return string(2,0);}
string push(const string& x,int b,Spec s){
 if(s.kind==0){unsigned a=(unsigned char)x[0]|((unsigned char)x[1]<<8);a=(2*a+b)&((1u<<s.w)-1);return string{char(a&255),char(a>>8)};}
 if(s.kind==1){int bit=(unsigned char)x[0],j=(unsigned char)x[1];if(bit==b){if(!j)return x;string y=x;y[1]=char(j<s.cap+s.mod-1?j+1:s.cap);return y;}string y{char(b),char(1)};y+=x.substr(1,s.n-1);return y;}
 int k=(unsigned char)x[0],v=(unsigned char)x[1];if(!k&&x.size()==2&&!v&&!b)return x;
 int a=2*v+b;if(k+1<s.w){string y=x;y[0]=char(k+1);y[1]=char(a);return y;}
 if(x.size()>2&&(unsigned char)x[2]==a){string y=x;y[0]=y[1]=0;int j=(unsigned char)y[3];y[3]=char(j<s.cap+s.mod-1?j+1:s.cap);return y;}
 string y{0,0,char(a),1};y+=x.substr(2,2*(s.n-1));return y;
}
Answer learn(const array<int,12>& row,Spec spec,int lim, ostream* out=nullptr){
 Side s[2];for(auto &d:s){d.a.push_back(Context{initial(spec)});d.id.emplace(d.a[0].str,0);d.a[0].incoming.push_back(0);}
 vector<uint64_t> todo{0};unordered_set<uint64_t> seen{0}; bool fail=false;
 auto add=[&](uint64_t x){if(seen.insert(x).second){todo.push_back(x);if(row[2*qOf(x)+bOf(x)]<0||(int)todo.size()>=lim)fail=true;}};
 auto pop=[&](uint64_t x,int edge,int pushed){int m=row[2*qOf(x)+bOf(x)],q=m%6,b=edge%2,pre=edge/2;if(m%12>=6)add(pack(q,b,pushed,pre));else add(pack(q,b,pre,pushed));};
 auto dfa=[&](int d,int i,int b){if(s[d].a[i].to[b]>=0)return s[d].a[i].to[b];string y=push(s[d].a[i].str,b,spec);auto it=s[d].id.find(y);int j;if(it!=s[d].id.end())j=it->second;else{j=s[d].a.size();if(j>=65536){fail=true;return 0;}s[d].id.emplace(y,j);s[d].a.push_back(Context{std::move(y)});}s[d].a[i].to[b]=j;return j;};
 for(size_t i=0;i<todo.size()&&!fail;i++){
  auto c=todo[i];int q=qOf(c),b=bOf(c),l=lOf(c),r=rOf(c),m=row[2*q+b];if(m<0){fail=true;break;}int w=m/12,d=m%12<6,x=d?r:l,z=d?l:r,j=dfa(d,x,w);if(fail)break;
  auto &inc=s[d].a[j].incoming;int edge=2*x+w;if(find(inc.begin(),inc.end(),edge)==inc.end()){inc.push_back(edge);for(auto [old,k]:s[d].a[j].wait){pop(old,edge,k);if(fail)break;}}if(fail)break;
  auto &other=s[1-d].a[z];other.wait.push_back({c,j});for(int e:other.incoming){pop(c,e,j);if(fail)break;}
 }
 if(!fail && out){
  *out << todo.size();
  for(auto &side:s){*out << ' ' << side.a.size();for(auto &ctx:side.a){*out<<' '<<max(0,ctx.to[0])<<','<<max(0,ctx.to[1])<<':';sort(ctx.incoming.begin(),ctx.incoming.end());for(int e:ctx.incoming)*out<<e%2<<','<<e/2<<';';}}
  *out << ' ';for(auto x:todo)*out<<2*qOf(x)+bOf(x)<<','<<lOf(x)<<','<<rOf(x)<<';';
  *out << '\n';
 }
 return fail?Answer{0,0,0}:Answer{(int)todo.size(),(int)s[0].a.size(),(int)s[1].a.size()};
}
array<int,12> decode(string t){array<int,12> a;for(int i=0;i<12;i++)a[i]=t[3*i]=='-'?-1:12*(t[3*i]-'0')+6*(t[3*i+1]=='R')+t[3*i+2]-'A';return a;}
vector<Spec> bank(){vector<Spec>a;for(int k=1;k<=10;k++)a.push_back({k,0,0,0,0});vector<Spec>b;for(int n=1;n<=4;n++)for(int c=1;c<=4;c++)for(int m=1;m<=4;m++)b.push_back({1,n,c,m,1});auto cmp=[](Spec x,Spec y){auto k=[](Spec s){return array<int,5>{s.w*s.n*(s.cap+s.mod-1),s.w,s.n,s.cap,s.mod};};return k(x)<k(y);};sort(b.begin(),b.end(),cmp);a.insert(a.end(),b.begin(),b.end());b.clear();for(int w=2;w<=6;w++)for(int n=1;n<=5;n++)for(int c=1;c<=4;c++)for(int m=1;m<=5;m++)b.push_back({w,n,c,m,2});sort(b.begin(),b.end(),cmp);a.insert(a.end(),b.begin(),b.end());b.clear();for(int n=1;n<=7;n++)for(int c=1;c<=7;c++)for(int m=1;m<=7;m++)if(max({n,c,m})>4)b.push_back({1,n,c,m,1});sort(b.begin(),b.end(),cmp);a.insert(a.end(),b.begin(),b.end());return a;}
int main(int argc,char**argv){if(argc!=4)return 1;ifstream f(argv[1]);ofstream cert(argv[2]),missing(argv[3]);string t;auto specs=bank();int i=0,good=0;while(f>>t){auto row=decode(t);bool ok=false;for(auto s:specs){auto a=learn(row,s,50000);if(a.states){cert<<t<<' ';auto b=learn(row,s,50000,&cert);if(!b.states)return 2;ok=true;good++;break;}}if(!ok)missing<<t<<'\n';if(++i%1000==0)cerr<<i<<' '<<good<<endl;}cerr<<"total "<<i<<" success "<<good<<endl;}
