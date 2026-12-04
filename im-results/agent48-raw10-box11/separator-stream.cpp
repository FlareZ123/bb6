#define BB6_RADIX_CORE_ONLY
#include "adaptive-dense.cpp"
#include <unordered_map>
#include <unordered_set>

// Boundary: C/E/F at empty working right word, C with pending 0,
// or F with pending 2. External right suffix remains completely unread.
struct Boundary {int q;string pending;};
Boundary boundary(const RP&p){
 int q=p->b.q;string u=p->b.u;
 if((q==C||q==E||q==F)&&u.empty())return {q,u};
 if((q==C&&u=="0")||(q==F&&u=="2"))return {q,u};
 throw runtime_error("invalid boundary "+to_string(q)+" "+u);
}
struct StreamEval{
 bool h;Writer&w;unordered_map<int,RadixCache> banks;unordered_set<string> active;uint64_t calls=0,misses=0;
 StreamEval(bool h,Writer&w):h(h),w(w){}
 int key(int kind,int q,const string&pending,int digit=0){return kind*100000+q*10000+(pending.empty()?0:pending[0]=='0'?1000:2000)+digit;}
 string activekey(int k,const string&l){return to_string(k)+":"+l;}
 RP lookup(int k,const S&s){++calls;auto i=banks.find(k);if(i==banks.end())return nullptr;return i->second.lookup(s);}
 void enter(int k,const S&s){++misses;if(!active.insert(activekey(k,s.l)).second)throw runtime_error("recursive stream cycle "+activekey(k,s.l));}
 RP leave(int k,const S&s,RP r,const vector<uint64_t>&kids){
  w.seq(r,kids);active.erase(activekey(k,s.l));banks[k].add(r);return r;
 }
 RP primitivePatch(const S&s){auto r=base(s,h);w.base(r);return r;}
 RP idPatch(const S&s){auto r=make_shared<Rule>();r->a=r->b={s.q,"",s.u};w.base(r);return r;}
 void join(RP&r,RP f,S&t,vector<uint64_t>&kids){
  if(r->terminal)throw runtime_error("join after halt");t=applyRule(*f,t);r=compose(r,f);if(w.out.is_open())kids.push_back(f->id);
 }
 // Extend a path ending in B/D through an arbitrary known working-right word,
 // without ever inspecting the external suffix beyond that word.
 void normalize(RP&r,S&t,vector<uint64_t>&kids){
  if(r->terminal)return;if(t.q!=B&&t.q!=D)throw runtime_error("normalize not B/D");
  string stream=t.u;auto f=dnorm(t.q,t.l);join(r,f,t,kids);if(r->terminal)return;
  Boundary b=boundary(f);
  for(char d:stream){f=feed(b,digit(d),t.l);join(r,f,t,kids);if(r->terminal)return;b=boundary(f);}
  if(t.q!=b.q||t.u!=b.pending)throw runtime_error("stream remainder mismatch");
 }
 RP dnorm(int q,const string&l){
  S s{q,l,""};int k=key(0,q,"");if(auto x=lookup(k,s))return x;enter(k,s);
  RP r=primitivePatch(s);vector<uint64_t>kids{r->id};S t=applyRule(*r,s);
  if(t.q==B||t.q==D)normalize(r,t,kids);
  if(!r->terminal)boundary(r);if(r->cu)throw runtime_error("DNorm closed right");
  return leave(k,s,r,kids);
 }
 RP feed(Boundary b,int d,const string&l){
  if(d<0||d>40)throw runtime_error("digit out of range");S s{b.q,l,b.pending+sym(d)};int k=key(1,b.q,b.pending,d);
  if(auto x=lookup(k,s))return x;enter(k,s);
  RP r;
  if(b.pending.empty()&&((b.q==C&&d==0)||(b.q==F&&d==2)))r=idPatch(s);
  else r=primitivePatch(s);
  vector<uint64_t>kids{r->id};S t=applyRule(*r,s);
  if(!r->terminal&&(t.q==B||t.q==D))normalize(r,t,kids);
  if(!r->terminal)boundary(r);if(r->cu)throw runtime_error("Feed closed right");
  return leave(k,s,r,kids);
 }
 RP finish(Boundary b,const string&l){
  S s{b.q,l,b.pending};int k=key(2,b.q,b.pending);if(auto x=lookup(k,s))return x;enter(k,s);
  RP r=primitivePatch(s);vector<uint64_t>kids{r->id};S t=applyRule(*r,s);
  if(!r->terminal&&(t.q==B||t.q==D)){
   normalize(r,t,kids);if(!r->terminal){auto f=finish(boundary(r),t.l);join(r,f,t,kids);}
  }
  if(!r->terminal&&(r->b.q!=A||!r->b.u.empty()))throw runtime_error("finish not A");if(!r->cu)throw runtime_error("finish open right");
  return leave(k,s,r,kids);
 }
 RP ret(const string&l){
  S s{A,l,""};RP r=primitivePatch(s);vector<uint64_t>kids{r->id};S t=applyRule(*r,s);normalize(r,t,kids);
  if(!r->terminal){auto f=finish(boundary(r),t.l);join(r,f,t,kids);}w.seq(r,kids);return r;
 }
 size_t count(){size_t n=0;for(auto&x:banks)n+=x.second.count;return n;}
};
int main(int argc,char**argv){bool h=argc>1&&string(argv[1])=="369";int goal=argc>2?atoi(argv[2]):1000;Writer w(argc>3?argv[3]:"");StreamEval e(h,w);S s{A,"",""};Z n=0,c=0;auto t=chrono::steady_clock::now();for(int i=1;i<=goal;i++){
 auto r=e.ret(s.l);s=applyRule(*r,s);n+=r->n;c+=r->c;w.root(r,s);
 cout<<(r->terminal?"HALT":"A")<<" "<<i<<" "<<n<<" "<<c<<" "<<s.l<<" "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 if(r->terminal){cerr<<"right "<<s.u<<endl;break;}if(i%100==0)cerr<<i<<" bank "<<e.count()<<" calls "<<e.calls<<" misses "<<e.misses<<endl;
}}
