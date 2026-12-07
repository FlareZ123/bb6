// Untrusted FAR discovery accelerator. A successful descriptor must be
// replayed by the Python certificate emitter and accepted by Lean.
#include <array>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <iostream>
#include <sstream>
#include <string>
#include <algorithm>
#include <cstdint>
using namespace std;
using Row=array<int,12>;
struct Key{
 uint64_t a=0,b=0,c=0,d=0,e=0,f=0;
 bool operator==(const Key& k)const{return a==k.a&&b==k.b&&c==k.c&&d==k.d&&e==k.e&&f==k.f;}
};
struct KH{
 static uint64_t mix(uint64_t a){a^=a>>30;a*=0xbf58476d1ce4e5b9ull;a^=a>>27;a*=0x94d049bb133111ebull;return a^(a>>31);}
 size_t operator()(const Key& k)const{return mix(k.a+0x9e3779b97f4a7c15ull)^mix(k.b+0x517cc1b727220a95ull)^mix(k.c+3)^mix(k.d+5)^mix(k.e+7)^mix(k.f+11);}
};
struct Spec{
 char kind;int k,m=0,c=0;bool skip=false;
 string label() const {
   if(kind=='c')return "count,"+to_string(k)+","+to_string(m)+","+to_string(c)+","+to_string(skip);
   if(kind=='g')return "g,"+to_string(k);
   if(kind=='r')return "r,"+to_string(k)+","+to_string(c)+","+to_string(m);
   if(kind=='m')return "gm,"+to_string(k)+","+to_string(m);
   if(kind=='f')return "f,"+to_string(k)+","+to_string(m);
   return "af,"+to_string(k)+","+to_string(m)+","+to_string(skip);
 }
 Key initial()const{Key x;if(kind=='f')x.c=1;return x;}
 Key push(Key x,int b)const{
   if(kind=='r'){
     int top=x.a&1,n=(x.a>>1)&127;
     if(top==b){
       if(n==0)return x;
       int z=n<c+m-1?n+1:c;
       x.a=(x.a&~(uint64_t(127)<<1))|(uint64_t(z)<<1);
     }else{
       uint64_t runs=(x.a>>1)<<7;
       runs|=1;
       uint64_t mask=(uint64_t(1)<<(7*k))-1;
       x.a=((runs&mask)<<1)|b;
     }
     return x;
   }
   uint64_t n=((x.a<<1)|b)&((uint64_t(1)<<k)-1);
   if(kind=='g'){x.a=n;return x;}
   if(kind=='c'){
      if(skip&&n==0){x.a=n;return x;}
      unsigned width=0;for(unsigned y=c+m-1;y;y>>=1)width++;
      uint64_t field=(uint64_t(1)<<width)-1;
      unsigned pos=n*width;
      uint64_t j=(x.b>>pos)&field;
      if(j==0&&n==0&&x.b==0&&!b){x.a=0;return x;}
      uint64_t z=j<c+m-1?j+1:c;
      x.a=n;x.b=(x.b&~(field<<pos))|(z<<pos);return x;
   }
   if(kind=='m'){x.b=x.a||x.b||b?(x.b+1)%m:0;x.a=n;return x;}
   if(kind=='f'){x.b=x.a||x.b||x.c!=1||b?(x.b+1)%m:0;x.a=n;x.c|=uint64_t(1)<<n;return x;}
   if(kind=='a'){
     if(!x.a&&!x.b&&!x.c&&!x.d&&!x.e&&!x.f&&!b)return x;
     x.a=n;x.b=(x.b+1)%m;
     if(!skip||n){
       unsigned bit=x.b*(1<<k)+n;
       if(bit>=256)abort();
       switch(bit/64){
         case 0:x.c|=uint64_t(1)<<(bit%64);break;
         case 1:x.d|=uint64_t(1)<<(bit%64);break;
         case 2:x.e|=uint64_t(1)<<(bit%64);break;
         case 3:x.f|=uint64_t(1)<<(bit%64);break;
       }
     }
     return x;
   }
   abort();
 }
};
struct C{int q,b,l,r;};
struct Edge{int b,pre;};
struct Wait{C x;int pushed;};
struct Stack{
 Spec s;
 vector<Key> key;
 unordered_map<Key,int,KH> id;
 vector<array<int,2>> next;
 vector<vector<Edge>> edges;
 vector<vector<Wait>> wait;
 Stack(Spec spec):s(spec){insert(s.initial());edges[0].push_back({0,0});}
 int insert(Key x){int i=key.size();id.emplace(x,i);key.push_back(x);next.push_back({-1,-1});edges.emplace_back();wait.emplace_back();return i;}
 pair<int,bool> push(int pre,int b){
   if(next[pre][b]>=0)return {next[pre][b],false};
   auto x=s.push(key[pre],b);auto it=id.find(x);
   int j=it==id.end()?insert(x):it->second;
   next[pre][b]=j;
   if(j==0&&pre==0&&b==0)return {j,false};
   edges[j].push_back({b,pre});
   return {j,true};
 }
};
struct Result{int l,r,n;};
Result learn(const Row& row,const Spec& a,const Spec& b,int cap){
 Stack S[2]={Stack(a),Stack(b)};
 vector<C> todo{{0,0,0,0}};
 unordered_set<uint64_t> seen{0};
 bool fail=false;
 auto add=[&](C c){
   if(fail)return;
   uint64_t code=(((uint64_t(c.l)<<20)|uint64_t(c.r))<<4)|(c.q*2+c.b);
   if(seen.insert(code).second){
     todo.push_back(c);
     if(row[c.q*2+c.b]<=0||int(todo.size())>=cap)fail=true;
   }
 };
 auto pop=[&](C x,Edge e,int pushed){
   int m=row[2*x.q+x.b]-1;
   if(m<0){fail=true;return;}
   int q=m>>2;
   if(m&1)add({q,e.b,pushed,e.pre});
   else add({q,e.b,e.pre,pushed});
 };
 for(size_t i=0;i<todo.size()&&!fail;i++){
   C x=todo[i];int m=row[2*x.q+x.b]-1;
   if(m<0){fail=true;break;}
   int w=(m>>1)&1,d=!(m&1),pre=d?x.r:x.l;
   auto [j,fresh]=S[d].push(pre,w);
   if(fresh){
     for(auto y:S[d].wait[j]){pop(y.x,{w,pre},y.pushed);if(fail)break;}
   }
   if(fail)break;
   int z=d?x.l:x.r;
   S[1-d].wait[z].push_back({x,j});
   for(auto e:S[1-d].edges[z]){pop(x,e,j);if(fail)break;}
 }
 if(fail)return {0,0,0};
 return {int(S[0].key.size()),int(S[1].key.size()),int(todo.size())};
}
vector<Spec> baseline(){
 vector<Spec> out;for(int k=1;k<=7;k++)out.push_back({'g',k});
 for(int n=1;n<=3;n++)for(int c=1;c<=4;c++)for(int m=1;m<=3;m++)out.push_back({'r',n,m,c});
 return out;
}
vector<Spec> extended(){
 vector<Spec> out;
 for(int k=8;k<=16;k++)out.push_back({'g',k});
 for(int k=1;k<=6;k++)for(int m=2;m<=6;m++)out.push_back({'m',k,m});
 for(int k=1;k<=5;k++)for(int m=1;m<=6;m++)out.push_back({'f',k,m});
 for(int k=1;k<=5;k++)for(int m=2;m<=8;m++)for(int skip=0;skip<=1;skip++)out.push_back({'a',k,m,0,bool(skip)});
 for(int n=1;n<=6;n++)for(int c=1;c<=6;c++)for(int m=1;m<=6;m++)if(n>3||c>4||m>3)out.push_back({'r',n,m,c});
 return out;
}
vector<Spec> deep(){
 vector<Spec> out;
 for(int k=18;k<=63;k+=2)out.push_back({'g',k});
 for(int k=1;k<=6;k++)for(int m=7;m<=12;m++)out.push_back({'m',k,m});
 for(int k=1;k<=6;k++)for(int m=1;m<=12;m++)if(k==6||m>6)out.push_back({'f',k,m});
 for(int k=1;k<=4;k++)for(int m=9;m<=16;m++)for(int skip=0;skip<=1;skip++)out.push_back({'a',k,m,0,bool(skip)});
 for(int k=1;k<=3;k++)for(int m=2;m<=9;m++)for(int c=1;c<=4;c++)for(int skip=0;skip<=1;skip++)out.push_back({'c',k,m,c,bool(skip)});
 for(int n=2;n<=8;n++)for(int c=1;c<=12;c++)for(int m=1;m<=8;m++)if(n>6||c>6||m>6)out.push_back({'r',n,m,c});
 return out;
}
int main(int argc,char**argv){
 bool ext=argc>1&&string(argv[1])=="extended";
 auto specs=argc>1&&string(argv[1])=="deep"?deep():ext?extended():baseline();
 int cap=argc>2?atoi(argv[2]):(ext?10000:5000);
 if(cap<2||cap>500000)return 2;
 string line;long long n=0,solved=0;
 while(getline(cin,line)){
   if(line.empty()||line[0]=='#')continue;
   replace(line.begin(),line.end(),',',' ');
   istringstream in(line);Row r;
   for(int &x:r)if(!(in>>x)||x< -1||x>24)return 2;
   n++;
   bool ok=false;
   for(auto s:specs){
     auto z=learn(r,s,s,cap);
     if(z.n){
       for(int i=0;i<12;i++)cout<<(i?",":"")<<r[i];
       cout<<'\t'<<s.label()<<'\t'<<z.l<<','<<z.r<<','<<z.n<<'\n';
       solved++;ok=true;break;
     }
   }
   if(!ok){for(int i=0;i<12;i++)cerr<<(i?",":"")<<r[i];cerr<<'\n';}
 }
 cout.flush();
 cerr<<"# total "<<n<<" solved "<<solved<<" unresolved "<<n-solved<<'\n';
}
