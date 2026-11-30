// Exact G16 sparse/fused carry-stream search, with checked signed 128-bit arithmetic.
// A range/cap/time failure is not a halting or nonhalting verdict.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using I=__int128_t;
using U=__uint128_t;
I plus(I a,I b){I c;if(__builtin_add_overflow(a,b,&c))throw std::overflow_error("integer addition");return c;}
I minus(I a,I b){I c;if(__builtin_sub_overflow(a,b,&c))throw std::overflow_error("integer subtraction");return c;}
I times(I a,I b){I c;if(__builtin_mul_overflow(a,b,&c))throw std::overflow_error("integer multiplication");return c;}
std::string dec(I x){if(!x)return "0";bool neg=x<0;U a=neg?U(-(x+1))+1:U(x);std::string s;while(a){s+=char('0'+a%10);a/=10;}if(neg)s+='-';std::reverse(s.begin(),s.end());return s;}
struct Event {I at,k,add;};
struct Word {I len=0,tail=0;std::vector<Event> ev;};
struct Stream {Word p;std::shared_ptr<const Word> q;};
struct Limit:std::runtime_error {using std::runtime_error::runtime_error;};
struct Search {
 std::size_t cap=4000000;
 uint64_t work=0,direct=0,maxDirect=500000000,maxWork=1000000000;
 uint64_t perLift=150000000;
 I t=0;
 std::size_t depth=0;
 std::vector<I> tail;
 Stream s;
 void tick(uint64_t start){if(++work>maxWork)throw std::runtime_error("global lift work limit");if(work-start>perLift)throw Limit("per-lift work limit");}
 I mass(const Word &w){I a=w.tail;for(auto e:w.ev)a=plus(a,plus(e.add,plus(e.k,6)));return a;}
 void checkPeriod(const Word &w){if(w.len<=0)throw std::logic_error("zero period");if(mass(w)!=times(8,w.len))throw std::logic_error("period mass invariant");}
 Word slice(const Word&w,I off){
  if(off==0)return w;
  if(off==w.len)return {};
  if(off<0||off>w.len)throw std::logic_error("cut bounds");
  auto it=std::lower_bound(w.ev.begin(),w.ev.end(),off,[](const Event&e,I a){return e.at<a;});
  if(it==w.ev.begin()||plus((it-1)->at,1)!=off)throw std::logic_error("cut not after carry");
  Word z;z.len=minus(w.len,off);z.tail=w.tail;z.ev.reserve(w.ev.end()-it);
  for(;it!=w.ev.end();++it)z.ev.push_back({minus(it->at,off),it->k,it->add});return z;
 }
 Stream after(const Stream &a,I off){
  if(off<=a.p.len)return {slice(a.p,off),a.q};
  I r=minus(off,a.p.len)%a.q->len;
  return {r?slice(*a.q,r):Word{},a.q};
 }
 Word join(const std::vector<const Word*>&ws){
  Word z;std::size_t n=0;for(auto w:ws){if(w->ev.size()>cap-n)throw Limit("joined carry cap");n+=w->ev.size();}
  z.ev.reserve(n);
  for(auto w:ws){
   bool first=true;for(auto e:w->ev){z.ev.push_back({plus(z.len,e.at),e.k,plus(e.add,first?z.tail:0)});first=false;}
   z.tail=plus(w->tail,first?z.tail:0);z.len=plus(z.len,w->len);
  }
  return z;
 }
 // Process an entire word through k ordinary levels at once, never storing
 // intermediate streams. Lower levels remain independent of upper states.
 Word run(const Word&w,std::vector<I>&x,std::size_t remaining,uint64_t start){
  Word z;z.len=w.len;z.ev.reserve(std::min(remaining,w.ev.size()/2+16));I add=0;
  for(const auto&e:w.ev){
   tick(start);x[0]=plus(x[0],e.add);I k=e.k;
   for(std::size_t i=0;i<x.size();i++){
    I r=plus(x[i],k);if(x[i]<2||r<0)throw std::logic_error("ordinary state");
    if(r&1){x[i]=plus(r,9)/2;I a=plus(r,3)/2;
     if(i+1<x.size())x[i+1]=plus(x[i+1],a);else add=plus(add,a);break;
    }
    x[i]=plus(r/2,2);k=minus(r/2,2);
    if(i+1==x.size()){
     if(z.ev.size()==remaining)throw Limit("carry cap");
     z.ev.push_back({e.at,k,add});add=0;
    }
   }
  }
  x[0]=plus(x[0],w.tail);z.tail=add;return z;
 }
 Stream lift(const Stream&a,std::vector<I>x){
  if(x.empty())throw std::logic_error("empty fused block");
  uint64_t start=work;
  Word p=run(a.p,x,cap,start);std::size_t count=p.ev.size();
  if(a.q->ev.empty())return {std::move(p),std::make_shared<Word>(Word{a.q->len,0,{}})};
  std::map<std::vector<I>,std::size_t> seen;
  std::vector<Word> words;
  while(!seen.count(x)){
   if(words.size()==1000)throw Limit("boundary-cycle cap");
   seen.emplace(x,words.size());
   words.push_back(run(*a.q,x,cap-count,start));count+=words.back().ev.size();
  }
  auto j=seen.at(x);std::vector<const Word*> pp{&p},qq;
  for(std::size_t i=0;i<words.size();i++)(i<j?pp:qq).push_back(&words[i]);
  Word q=join(qq);checkPeriod(q);
  return {join(pp),std::make_shared<Word>(std::move(q))};
 }
 struct Next {bool hitEvent=false,trap=false;I dt=0,Q=0;};
 // Direct-tail replay uses only the exact anchor carry events.  Repetition
 // tests ignore the top value: it has no causal influence on top-event time.
 Next next(){
  I off=0;
  auto process=[&](const Word&w)->Next{
   for(auto e:w.ev){
    if(direct==maxDirect)return {false,false,plus(off,e.at),0};
    ++direct;tail[0]=plus(tail[0],e.add);I k=e.k;
    for(std::size_t i=0;i<tail.size();i++){
     if(i+1==tail.size())return {true,false,plus(plus(off,e.at),1),plus(plus(tail[i],k),4)};
     I r=plus(tail[i],k);if(r<0||tail[i]<2)throw std::logic_error("tail ordinary");
     if(r&1){tail[i]=plus(r,9)/2;tail[i+1]=plus(tail[i+1],plus(r,3)/2);break;}
     tail[i]=plus(r/2,2);k=minus(r/2,2);
    }
   }
   tail[0]=plus(tail[0],w.tail);off=plus(off,w.len);return {};
  };
  auto z=process(s.p);if(z.hitEvent||direct==maxDirect)return z.hitEvent?z:Next{false,false,z.dt?z.dt:off,0};
  if(s.q->ev.empty())return {false,true,off,0};
  std::set<std::vector<I>> seen;
  while(true){
   std::vector<I> lower(tail.begin(),tail.end()-1);
   if(!seen.insert(lower).second)return {false,true,off,0};
   if(seen.size()>1000000)throw std::runtime_error("direct boundary state cap");
   auto z=process(*s.q);if(z.hitEvent||direct==maxDirect)return z.hitEvent?z:Next{false,false,z.dt?z.dt:off,0};
  }
 }
 std::set<std::size_t> failed;
 void reanchor(){
  while(tail.size()>1){
   bool ok=false;
   std::vector<std::size_t> tries{1,2,3,4,6,8};
   for(auto k:tries){
    if(k>=tail.size()||failed.count(k))continue;
    try{
     std::vector<I> lower(tail.begin(),tail.begin()+k);
     auto z=lift(s,std::move(lower));s=std::move(z);tail.erase(tail.begin(),tail.begin()+k);depth+=k;failed.clear();ok=true;
     std::cout<<"{\"type\":\"anchor\",\"t\":\""<<dec(t)<<"\",\"depth\":"<<depth<<",\"period\":\""<<dec(s.q->len)<<"\",\"carries\":"<<s.q->ev.size()<<",\"work\":"<<work<<"}"<<std::endl;break;
    }catch(const Limit&e){failed.insert(k);std::cout<<"{\"type\":\"cap\",\"depth\":"<<depth<<",\"k\":"<<k<<",\"reason\":\""<<e.what()<<"\",\"work\":"<<work<<"}"<<std::endl;}
   }
   if(!ok)break;
  }
 }
 void solve(std::size_t target){
  s={Word{},std::make_shared<Word>(Word{1,0,{{0,2,0}}})};tail={9,10};reanchor();
  for(std::size_t n=1;n<=target;n++){
   auto z=next();
   if(!z.hitEvent){std::cout<<"{\"type\":\""<<(z.trap?"trap":"cutoff")<<"\",\"horizon\":\""<<dec(plus(t,z.dt))<<"\",\"direct\":"<<direct<<",\"work\":"<<work<<"}"<<std::endl;return;}
   t=plus(t,z.dt);I w=z.Q;unsigned v=0;while(w>0&&!(w&1)){w/=2;++v;}
   std::cout<<"{\"type\":\"event\",\"index\":"<<n<<",\"t\":\""<<dec(t)<<"\",\"P\":\""<<dec(minus(z.Q,2))<<"\",\"m\":"<<depth+tail.size()<<",\"v\":"<<v<<",\"odd\":\""<<dec(w)<<"\",\"hit\":"<<(w==1?"true":"false")<<",\"direct\":"<<direct<<",\"work\":"<<work<<"}"<<std::endl;
   if(w==1)return;if(w<3)throw std::logic_error("unexpected odd part");if(n==target)return;
   s=after(s,z.dt);tail.pop_back();I q=z.Q;
   for(unsigned j=0;j<v;j++){q/=2;tail.push_back(q);}
   tail.push_back(plus(w,5)/2);tail.push_back(minus(w,1)/2);
   reanchor();
  }
 }
};
int main(int argc,char**argv){
 try{Search g;std::size_t n=argc>1?std::stoull(argv[1]):100;
  if(argc>2)g.cap=std::stoull(argv[2]);if(argc>3)g.maxDirect=std::stoull(argv[3]);if(argc>4)g.maxWork=std::stoull(argv[4]);
  g.solve(n);
 }catch(const std::exception&e){std::cerr<<"STOP: "<<e.what()<<"\n";return 2;}
}
