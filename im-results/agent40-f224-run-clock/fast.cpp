// Exact accelerated simulation of the F224 word map, with subtree summaries.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
using U=uint64_t; using W=unsigned __int128;
constexpr size_t INF=std::numeric_limits<size_t>::max();
struct Node {Node *l=nullptr,*r=nullptr; U a,pri,sum,odd; size_t n; size_t b1[2],b34[2];};
static U rng=0x5d024f39a1dce7b9ULL;
U random64(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
size_t size(Node*t){return t?t->n:0;} U sum(Node*t){return t?t->sum:0;} U odd(Node*t){return t?t->odd:0;}
size_t off(size_t x,size_t y){return x==INF?INF:x+y;}
void pull(Node*t){
 size_t l=size(t->l); t->n=l+1+size(t->r);t->sum=sum(t->l)+t->a+sum(t->r);t->odd=odd(t->l)+(t->a&1)+odd(t->r);
 for(size_t p=0;p<2;++p){
  t->b1[p]=t->l?t->l->b1[p]:INF;t->b34[p]=t->l?t->l->b34[p]:INF;
  if((l&1)==p){if(t->a!=1)t->b1[p]=std::min(t->b1[p],l);if(t->a!=3&&t->a!=4)t->b34[p]=std::min(t->b34[p],l);}
  if(t->r){size_t q=p^((l+1)&1);t->b1[p]=std::min(t->b1[p],off(t->r->b1[q],l+1));t->b34[p]=std::min(t->b34[p],off(t->r->b34[q],l+1));}
 }
}
std::vector<Node*> pool;
Node* newnode(U a){Node*t;if(pool.empty())t=new Node;else {t=pool.back();pool.pop_back();}t->l=t->r=nullptr;t->a=a;t->pri=random64();pull(t);return t;}
Node* merge(Node*a,Node*b){if(!a)return b;if(!b)return a;if(a->pri>b->pri){a->r=merge(a->r,b);pull(a);return a;}b->l=merge(a,b->l);pull(b);return b;}
std::pair<Node*,Node*> split(Node*t,size_t k){if(!t)return {nullptr,nullptr};size_t l=size(t->l);if(k<=l){auto [a,b]=split(t->l,k);t->l=b;pull(t);return {a,t};}auto [a,b]=split(t->r,k-l-1);t->r=a;pull(t);return {t,b};}
U first(Node*t){assert(t);while(t->l)t=t->l;return t->a;}
void setfirst(Node*t,U a){assert(t);if(t->l)setfirst(t->l,a);else t->a=a;pull(t);}
U pop(Node*&t){assert(t);auto[a,b]=split(t,1);t=b;U x=a->a;assert(!a->l&&!a->r);pool.push_back(a);return x;}
void append(Node*&t,U x){t=merge(t,newnode(x));}
void collect(Node*t,std::vector<U>&v){if(!t)return;collect(t->l,v);v.push_back(t->a);collect(t->r,v);}
std::string str(W x){if(!x)return "0";std::string s;while(x){s.push_back('0'+x%10);x/=10;}std::reverse(s.begin(),s.end());return s;}
struct Result{bool live;W clock;size_t exceptions;int turn;};
Result step(Node*&root){
 size_t n=size(root),j=root?root->b1[1]:INF,k=(j==INF?n:j)/2;
 auto [prefix,tail]=split(root,2*k); U sa=sum(prefix)-k,oa=odd(prefix)-k;
 Node*out=nullptr; U pending=0;size_t ex=0;
 auto emit=[&](bool bit){if(bit)++pending;else{append(out,pending);pending=0;}};
 auto alt=[&](U a,bool g){for(U i=0;i<a;++i)emit(g^((a-i-1)&1));};
 auto ones=[&](U a){assert(a<=std::numeric_limits<U>::max()-pending);pending+=a;};
 while(prefix){
  size_t p=prefix->b34[0];if(p==INF)p=size(prefix);
  if(p){auto [normal,rem]=split(prefix,p);prefix=rem;assert((p&1)==0);U a=first(normal);assert(a==3||a==4);setfirst(normal,pending+(a==4));pending=3;out=merge(out,normal);}
  if(prefix){U a=pop(prefix),b=pop(prefix);assert(b==1);++ex;alt(a,false);ones(3);}
 }
 U a=tail?pop(tail):0; int turn=0; bool g=true;U terminalCost=9;
 if(!tail){alt(a,true);emit(0);ones(3);emit(0);turn=3;}
 else{
  U b=pop(tail);assert(b!=1);
  if(b>=2){g=false;alt(a,false);ones(3);emit(0);ones(b-2);emit(0);turn=1;}
  else if(!tail){alt(a,true);emit(0);ones(3);emit(0);turn=3;}
  else{U c=pop(tail);if(c>=1){alt(a,true);emit(0);emit(1);emit(0);ones(c);emit(0);turn=2;terminalCost=7;}
   else if(!tail){alt(a,true);emit(0);ones(3);emit(0);turn=3;}
   else{U d=pop(tail);if(d){root=merge(out,tail);return {false,W(sa)+W(5)*k+a+4,ex,4};}alt(a,true);emit(0);ones(3);emit(0);turn=3;}
  }
 }
 assert(pending==0);root=merge(out,tail);
 W clock=W(2)*sa+W(8)*k+W(2)*oa+W(2)*(g^(a&1))+W(2)*a+terminalCost+2;
 return {true,clock,ex,turn};
}
int main(int argc,char**argv){U limit=argc>1?std::stoull(argv[1]):1000,report=argc>2?std::stoull(argv[2]):1000;bool verbose=argc>3;Node*t=newnode(3);W clock=9;U turns[5]={},maxex=0;auto start=std::chrono::steady_clock::now();
 assert(report>0);
 for(U i=0;i<limit;++i){
  if(verbose||i%report==0){std::cout<<i<<" runs="<<size(t)<<" bits="<<size(t)+sum(t)<<" clock="<<str(clock)<<" maxex="<<maxex;
   if(verbose){std::vector<U> v;collect(t,v);std::cout<<" seq=";for(U x:v)std::cout<<x<<",";}std::cout<<"\n"<<std::flush;}
  auto r=step(t);if(!r.live){std::cout<<"BAD at macro "<<i<<" clock="<<str(clock)<<" queried_at="<<str(clock+r.clock)<<"\n";return 0;}clock+=r.clock;++turns[r.turn];maxex=std::max<U>(maxex,r.exceptions);
 }
 std::cout<<"DONE "<<limit<<" runs="<<size(t)<<" bits="<<size(t)+sum(t)<<" clock="<<str(clock)<<" maxex="<<maxex<<" turns="<<turns[1]<<","<<turns[2]<<","<<turns[3]<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}
