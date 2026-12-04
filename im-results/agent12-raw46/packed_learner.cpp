#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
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
// Support-congruent quotient of a sparse bidirectional certificate.
// Two stack summaries may merge only when their sets of (q,b,other)
// reachable configurations agree and their two deterministic pushes
// respect the partition. Popping the merged class then sees no new
// control/right (or control/left) combinations: every old destination
// representative supports exactly the same configurations.
bool compact_side(Side (&s)[2], vector<uint64_t>& todo, int d){
 auto &a=s[d].a;const int n=a.size();
 vector<vector<uint64_t>> support(n);
 for(auto x:todo){
  int i=d?rOf(x):lOf(x), other=d?lOf(x):rOf(x);
  support[i].push_back(((uint64_t)(2*qOf(x)+bOf(x))<<16)|other);
 }
 vector<int> cls(n);map<vector<uint64_t>,int> colors;
 for(int i=0;i<n;i++){
  auto &v=support[i];sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
  auto [it,ins]=colors.emplace(v,(int)colors.size());cls[i]=it->second;
 }
 // Only refine, never coarsen, so termination follows from finite n.
 while(true){
  map<array<int,3>,int> next;vector<int> c(n);
  for(int i=0;i<n;i++){
   array<int,3> k{cls[i],cls[max(0,a[i].to[0])],cls[max(0,a[i].to[1])]};
   auto [it,ins]=next.emplace(k,(int)next.size());c[i]=it->second;
  }
  if(c==cls)break;
  cls.swap(c);
 }
 int m=*max_element(cls.begin(),cls.end())+1;
 if(m==n)return false;
 if(cls[0]!=0)throw runtime_error("initial quotient index");
 vector<Context> b(m);
 for(int i=0;i<n;i++){
  auto &v=b[cls[i]];
  for(int bit=0;bit<2;bit++){
   int j=cls[max(0,a[i].to[bit])];
   if(v.to[bit]>=0&&v.to[bit]!=j)throw runtime_error("push not congruent");
   v.to[bit]=j;
  }
  for(int e:a[i].incoming)v.incoming.push_back(2*cls[e/2]+e%2);
 }
 for(auto &v:b){sort(v.incoming.begin(),v.incoming.end());v.incoming.erase(unique(v.incoming.begin(),v.incoming.end()),v.incoming.end());}
 for(auto &x:todo)x=pack(qOf(x),bOf(x),d?lOf(x):cls[lOf(x)],d?cls[rOf(x)]:rOf(x));
 sort(todo.begin(),todo.end());todo.erase(unique(todo.begin(),todo.end()),todo.end());
 a.swap(b);s[d].id.clear();return true;
}
bool verify(const array<int,12>& row,const Side (&s)[2],const vector<uint64_t>& todo){
 unordered_set<uint64_t> seen(todo.begin(),todo.end());
 if(!seen.count(0))return false;
 for(int d=0;d<2;d++)
  if(find(s[d].a[0].incoming.begin(),s[d].a[0].incoming.end(),0)==s[d].a[0].incoming.end())return false;
 for(auto x:todo){
  int q=qOf(x),b=bOf(x),l=lOf(x),r=rOf(x),m=row[2*q+b];
  if(m<0)return false;
  int w=m/12,d=m%12<6,u=d?r:l,v=d?l:r;
  int j=max(0,s[d].a[u].to[w]);
  auto &inc=s[d].a[j].incoming;
  if(find(inc.begin(),inc.end(),2*u+w)==inc.end())return false;
  for(int e:s[1-d].a[v].incoming)
   if(!seen.count(d?pack(m%6,e%2,e/2,j):pack(m%6,e%2,j,e/2)))return false;
 }
 return true;
}

Answer learn(const array<int,12>& row,Spec left,Spec right,int lim, ostream* out=nullptr){
 Spec spec[2]{left,right};Side s[2];for(int i=0;i<2;i++){auto &d=s[i];d.a.push_back(Context{initial(spec[i])});d.id.emplace(d.a[0].str,0);d.a[0].incoming.push_back(0);}
 vector<uint64_t> todo{0};unordered_set<uint64_t> seen{0}; bool fail=false;
 auto add=[&](uint64_t x){if(seen.insert(x).second){todo.push_back(x);if(row[2*qOf(x)+bOf(x)]<0||(int)todo.size()>=lim)fail=true;}};
 auto pop=[&](uint64_t x,int edge,int pushed){int m=row[2*qOf(x)+bOf(x)],q=m%6,b=edge%2,pre=edge/2;if(m%12>=6)add(pack(q,b,pushed,pre));else add(pack(q,b,pre,pushed));};
 auto dfa=[&](int d,int i,int b){if(s[d].a[i].to[b]>=0)return s[d].a[i].to[b];string y=push(s[d].a[i].str,b,spec[d]);auto it=s[d].id.find(y);int j;if(it!=s[d].id.end())j=it->second;else{j=s[d].a.size();if(j>=65536){fail=true;return 0;}s[d].id.emplace(y,j);s[d].a.push_back(Context{std::move(y)});}s[d].a[i].to[b]=j;return j;};
 for(size_t i=0;i<todo.size()&&!fail;i++){
  auto c=todo[i];int q=qOf(c),b=bOf(c),l=lOf(c),r=rOf(c),m=row[2*q+b];if(m<0){fail=true;break;}int w=m/12,d=m%12<6,x=d?r:l,z=d?l:r,j=dfa(d,x,w);if(fail)break;
  auto &inc=s[d].a[j].incoming;int edge=2*x+w;if(find(inc.begin(),inc.end(),edge)==inc.end()){inc.push_back(edge);for(auto [old,k]:s[d].a[j].wait){pop(old,edge,k);if(fail)break;}}if(fail)break;
  auto &other=s[1-d].a[z];other.wait.push_back({c,j});for(int e:other.incoming){pop(c,e,j);if(fail)break;}
 }
 if(!fail){
  // Exact congruence quotient; recompute the opposite support after each merge.
  while(true){bool l=compact_side(s,todo,0),r=compact_side(s,todo,1);if(!l&&!r)break;}
  if(!verify(row,s,todo))throw runtime_error("quotient certificate failed independent closure check");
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
int main(int argc,char**argv){
 if(argc!=4)return 1;
 ifstream f(argv[1]);ofstream cert(argv[2]),missing(argv[3]);
 if(!f||!cert||!missing)return 2;
 string t;auto specs=bank();int i=0,good=0;
 while(f>>t){
  auto row=decode(t);int best=0;Spec left{},right{};
  for(auto s:specs){
   auto a=learn(row,s,s,50000);
   if(a.states){best=a.states;left=right=s;break;}
  }
  if(best){
   int first=best;
   // Oversized certificates dominate kernel checking. A bounded asymmetric
   // coordinate search changes only the candidate invariant, never its checker.
   if(best>1800){
    int trials=0;
    for(int pass=0;pass<2&&best>1800;pass++){
     int before=best;
     for(int d=0;d<2&&best>1800;d++){
      for(size_t j=0;j<min<size_t>(specs.size(),180)&&best>1800;j++){
       auto s=specs[j];auto a=learn(row,d?left:s,d?s:right, min(50000,max(4000,4*best)));
       ++trials;
       if(a.states&&a.states<best){best=a.states;if(d)right=s;else left=s;}
      }
     }
     if(best==before)break;
    }
    cerr<<"compact "<<t<<" first "<<first<<" best "<<best<<" trials "<<trials<<'\n';
   }
   cert<<t<<' ';auto b=learn(row,left,right,50000,&cert);
   if(b.states!=best)return 3;good++;
  }else missing<<t<<'\n';
  if(++i%1000==0)cerr<<i<<' '<<good<<endl;
 }
 cerr<<"total "<<i<<" success "<<good<<endl;
}
