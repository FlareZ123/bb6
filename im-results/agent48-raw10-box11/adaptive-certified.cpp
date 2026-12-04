#include <algorithm>
#include <array>
#include <boost/multiprecision/cpp_int.hpp>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <memory>
#include <map>
#include <fstream>
using namespace std;
using Z=boost::multiprecision::cpp_int;
enum {A,B,C,D,E,F,H};
struct S {int q; string l,u;};
char sym(int d){if(d<0||d>40)throw runtime_error("digit overflow");return char('0'+d);}
int digit(char a){if(a<'0'||a>'X')throw runtime_error("invalid digit");return a-'0';}
void push(string& s,string p){s.insert(0,p);}
int primitive(S& s,bool h369){
 char a=s.l.empty()?'e':s.l[0],x=s.u.empty()?'e':s.u[0],y=s.u.size()<2?'e':s.u[1];
 auto popL=[&](){s.l.erase(0,1);};auto popU=[&](){s.u.erase(0,1);};
 if(s.q==A){if(!s.u.empty())throw runtime_error("A invariant");s.q=D;s.u="1";return 3;}
 if(s.q==B||s.q==D){
  if(a=='e'){s.q=E;return 5;}
  popL();
  if(a=='0'){s.q=D;push(s.u,"1");return 2;}
  if(a=='1'){s.q=h369?D:B;push(s.u,"2");return 3;}
  if(a=='2'){if(h369){s.q=D;push(s.u,"3");return 4;}s.q=E;push(s.l,"0");return 7;}
  if(a=='4'){s.q=C;push(s.l,"00");return 5;}
  if(a=='5'){s.q=C;push(s.l,"01");return 5;}
  throw runtime_error("bad left symbol");
 }
 if(s.q==C){
  if(x=='e'){s.q=A;return 2;}
  popU();
  if(x=='0'){s.q=D;if(y!='e')s.u[0]=sym(digit(y)+1);return 1;}
  if(x=='1'){s.q=E;return 4;}
  s.q=D;push(s.u,string("1")+sym(digit(x)-2));return 5;
 }
 if(s.q==E){
  if(x=='e'){s.q=A;push(s.l,"1");return 1;}
  popU();
  if(x=='0'){s.q=F;push(s.l,"1");return 1;}
  if(x=='1'){s.q=C;push(s.l,"4");return 2;}
  if(x=='2'){push(s.l,"1");return 3;}
  s.q=h369?D:B;push(s.u,string("21")+sym(digit(x)-3));return 7;
 }
 if(s.q==F){
  if(x=='e'){s.q=h369?D:B;s.u="2";return 5;}
  if(x=='0'){s.q=H;return 0;}
  popU();
  if(x=='1'){s.q=C;push(s.l,"0");return 2;}
  if(x=='2'){
   if(y=='e'){s.q=A;push(s.l,"2");return 4;}
   popU();
   if(y=='0'){push(s.l,"2");return 4;}
   if(y=='1'){s.q=C;push(s.l,"5");return 5;}
   if(y=='2'){s.q=E;push(s.l,"2");return 6;}
   s.q=D;push(s.l,"2");push(s.u,string("1")+sym(digit(y)-3));return 7;
  }
  s.q=h369?D:B;push(s.u,string("2")+sym(digit(x)-3));return 5;
 }
 throw runtime_error("bad q");
}
struct Rule{
 S a,b; bool cl=false,cu=false,terminal=false; Z n=0,c=0; uint64_t id=0; size_t level=0;
};
using RP=shared_ptr<Rule>;
bool starts(const string&a,const string&b){return a.size()>=b.size()&&a.compare(0,b.size(),b)==0;}
bool match(const string&v,const string&p,bool closed){return starts(v,p)&&(!closed||v.size()==p.size());}
S applyRule(const Rule&r,const S&s){
 if(s.q!=r.a.q||!match(s.l,r.a.l,r.cl)||!match(s.u,r.a.u,r.cu))throw runtime_error("invalid application");
 return {r.b.q,r.b.l+s.l.substr(r.a.l.size()),r.b.u+s.u.substr(r.a.u.size())};
}
struct Guard{string a,b;bool c;};
Guard composeStack(const string&a,const string&b,bool c,const string&x,const string&y,bool z){
 if(starts(b,x)){
  string tail=b.substr(x.size());
  if(z&&!tail.empty())throw runtime_error("closed 2");
  return {a,y+tail,c||z};
 }
 if(starts(x,b)){
  string extra=x.substr(b.size());
  if(c&&!extra.empty())throw runtime_error("closed 1");
  return {a+extra,y,c||z};
 }
 throw runtime_error("composition mismatch");
}
RP compose(const RP&f,const RP&g){
 if(f->b.q!=g->a.q||f->terminal)throw runtime_error("mode compose");
 auto l=composeStack(f->a.l,f->b.l,f->cl,g->a.l,g->b.l,g->cl);
 auto u=composeStack(f->a.u,f->b.u,f->cu,g->a.u,g->b.u,g->cu);
 auto r=make_shared<Rule>();
 r->a={f->a.q,move(l.a),move(u.a)};r->b={g->b.q,move(l.b),move(u.b)};
 r->cl=l.c;r->cu=u.c;r->terminal=g->terminal;r->n=f->n+g->n;r->c=f->c+g->c;
 return r;
}
RP base(const S&s,bool h369){
 auto r=make_shared<Rule>();r->a.q=s.q;
 size_t nl=0,nu=0; bool cl=false,cu=false;
 if(s.q==A){if(!s.u.empty())throw runtime_error("A invariant");cu=true;}
 else if(s.q==B||s.q==D){nl=min(size_t(1),s.l.size());cl=s.l.empty();}
 else{
  nu=min(size_t(1),s.u.size());cu=s.u.empty();
  if(!s.u.empty()&&((s.q==C&&s.u[0]=='0')||(s.q==F&&s.u[0]=='2'))){nu=min(size_t(2),s.u.size());cu=s.u.size()==1;}
 }
 r->a.l=s.l.substr(0,nl);r->a.u=s.u.substr(0,nu);
 r->cl=cl;r->cu=cu;r->b=r->a;
 int c=primitive(r->b,h369);
 if(r->b.q==H){r->terminal=true;r->b=r->a;}else{r->n=1;r->c=c;}
 return r;
}
// Per-level prefix trie; each matching rule is individually sound.
// Prefer longest macro clock among cached applicable rules.
struct UNode {
 map<char,unique_ptr<UNode>> kids;
 array<RP,4> rules;
};
struct LNode{
 map<char,unique_ptr<LNode>> kids;
 unique_ptr<UNode> right;
};
struct Cache{
 array<LNode,6> roots;
 size_t count=0;
 RP lookup(const S&s)const{
  const LNode*p=&roots.at(s.q); RP best;
  for(size_t l=0;;++l){
   if(p->right){
    const UNode*u=p->right.get();
    for(size_t k=0;;++k){
     for(int j=0;j<4;j++)if(u->rules[j]&&(!(j&1)||l==s.l.size())&&(!(j&2)||k==s.u.size())&&(!best||u->rules[j]->n>best->n))best=u->rules[j];
     if(k==s.u.size())break;
     auto it=u->kids.find(s.u[k]);if(it==u->kids.end())break;u=it->second.get();
    }
   }
   if(l==s.l.size())break;
   auto it=p->kids.find(s.l[l]);if(it==p->kids.end())break;p=it->second.get();
  }
  return best;
 }
 void add(RP r){
  LNode*p=&roots.at(r->a.q);
  for(char c:r->a.l){auto&u=p->kids[c];if(!u)u=make_unique<LNode>();p=u.get();}
  if(!p->right)p->right=make_unique<UNode>();UNode*u=p->right.get();
  for(char c:r->a.u){auto&v=u->kids[c];if(!v)v=make_unique<UNode>();u=v.get();}
  auto& slot=u->rules[int(r->cl)+2*int(r->cu)];if(!slot){++count;slot=move(r);}else if(r->n>slot->n)slot=move(r);
 }
};
// Optional certificate stream: each B line is a checked base patch; S lines
// compose earlier IDs, and R lines record concrete root applications.
// A terminal query emits a zero-clock identity; its guard is checked separately.
struct Writer{
 ofstream out; uint64_t next=0;
 explicit Writer(const string& path){if(!path.empty()){out.open(path);if(!out)throw runtime_error("certificate open");}}
 static string word(const string&s){return s.empty()?"-":s;}
 void base(const RP&r){
  if(!out.is_open())return;
  r->id=next++;
  out<<"B "<<r->n<<" "<<r->c<<" "<<r->a.q<<" "<<r->b.q<<" "<<r->cl<<" "<<r->cu<<" "
     <<word(r->a.l)<<" "<<word(r->a.u)<<" "<<word(r->b.l)<<" "<<word(r->b.u)<<"\n";
 }
 void seq(const RP&r,const vector<uint64_t>& kids){
  if(!out.is_open())return;
  if(kids.size()==1){r->id=kids[0];return;}
  r->id=next++;
  out<<"S";for(auto i:kids)out<<" "<<i;out<<"\n";
 }
 void root(const RP&r,const S&s){
  if(out.is_open())out<<"R "<<r->id<<" "<<r->terminal<<" "<<s.q<<" "<<word(s.l)<<" "<<word(s.u)<<"\n";
 }
};
bool contains(const Rule&r){
 return r.a.q==r.b.q&&!r.terminal&&r.c>0&&
     match(r.b.l,r.a.l,r.cl)&&match(r.b.u,r.a.u,r.cu);
}
#ifndef BB6_PATCH_CORE_ONLY
struct Adaptive{
 vector<Cache> caches;vector<uint64_t>calls,misses;vector<size_t>ks;bool h369;size_t cap;Writer& writer;
 Adaptive(vector<size_t> widths,bool h,size_t cap,Writer& w):caches(widths.size()+1),calls(widths.size()+1),misses(widths.size()+1),ks(widths),h369(h),cap(cap),writer(w){}
 RP query(int k,const S&s){
  ++calls[k];if(auto r=caches[k].lookup(s))return r;
  ++misses[k];RP r;
  if(k==0){r=base(s,h369);writer.base(r);}
  else{
   S t=s;r=query(k-1,t);t=applyRule(*r,t);
   vector<uint64_t> kids;if(writer.out.is_open())kids.push_back(r->id);
   for(size_t ops=1;ops<100000&&!r->terminal&&t.q!=A;ops++){
    RP child=query(k-1,t);
    RP rr=compose(r,child);
    if(rr->a.l.size()>ks[k-1]||rr->a.u.size()>ks[k-1])break;
    t=applyRule(*child,t);r=move(rr);
    if(writer.out.is_open())kids.push_back(child->id);
   }
   writer.seq(r,kids);
  }
  if(caches[k].count<cap)caches[k].add(r);
  return r;
 }
};
int main(int argc,char**argv){
 bool h=argc>1&&string(argv[1])=="369";
 int goal=argc>2?atoi(argv[2]):200;
 size_t cap=argc>3?stoull(argv[3]):100000;
 vector<size_t> ks={4,8,16,32,64,128,256};
 if(argc>4){ks.clear();string s=argv[4];for(size_t p=0;p<s.size();){size_t e=s.find(',',p);ks.push_back(stoull(s.substr(p,e-p)));if(e==string::npos)break;p=e+1;}}
 Writer writer(argc>5?argv[5]:"");Adaptive pow(ks,h,cap,writer);S s{A,"",""};Z n=0,c=0;int r=0;uint64_t jumps=0;
 auto start=chrono::steady_clock::now();
 while(r<goal){
  auto a=pow.query(ks.size(),s);s=applyRule(*a,s);writer.root(a,s);n+=a->n;c+=a->c;++jumps;
  if(contains(*a)){cout<<"LOOP PATCH "<<n<<" "<<c<<endl;break;}
  if(a->terminal){cout<<"HALT "<<n<<" "<<c<<" "<<s.l<<" "<<s.u<<endl;break;}
  if(s.q==A){
   ++r;cout<<"A "<<r<<" "<<n<<" "<<c<<" "<<s.l<<" "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  }
 }
 cerr<<"jumps "<<jumps<<endl;
 for(size_t i=0;i<pow.caches.size();++i)if(pow.calls[i]>1)cerr<<i<<": "<<pow.calls[i]<<" "<<pow.misses[i]<<" "<<pow.caches[i].count<<endl;
}

#endif
