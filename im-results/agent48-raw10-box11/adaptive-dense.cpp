// Dense-width shared radix cache; exact transitions and proof writer are
// imported from the baseline implementation without duplication.
#define BB6_PATCH_CORE_ONLY
#include "adaptive-certified.cpp"

template<class Node> using Edges=vector<pair<string,unique_ptr<Node>>>;
struct RadixU {Edges<RadixU> kids;array<RP,4> rules;};
struct RadixL {Edges<RadixL> kids;unique_ptr<RadixU> right;};

// Retain only keys and actual branching nodes, not every character.
template<class Node> Node* ensure(Node*p,const string&w){
 size_t pos=0;while(pos<w.size()){
  auto it=find_if(p->kids.begin(),p->kids.end(),[&](const auto&e){return e.first[0]==w[pos];});
  if(it==p->kids.end()){p->kids.emplace_back(w.substr(pos),make_unique<Node>());return p->kids.back().second.get();}
  size_t j=0;while(j<it->first.size()&&pos+j<w.size()&&it->first[j]==w[pos+j])++j;
  if(j<it->first.size()){
   auto old=move(it->second);string rest=it->first.substr(j);it->first.resize(j);it->second=make_unique<Node>();
   it->second->kids.emplace_back(move(rest),move(old));
  }
  p=it->second.get();pos+=j;
 }
 return p;
}
template<class Node> const Node* descend(const Node*p,const string&w,size_t& pos,size_t width){
 if(pos>=w.size()||pos>=width)return nullptr;
 for(const auto&e:p->kids)if(e.first[0]==w[pos]){
  if(e.first.size()>width-pos||w.compare(pos,e.first.size(),e.first)!=0)return nullptr;
  pos+=e.first.size();return e.second.get();
 }
 return nullptr;
}
struct RadixCache{
 array<RadixL,6> roots;size_t count=0;
 RP lookup(const S&s,size_t width=SIZE_MAX)const{
  const RadixL*p=&roots.at(s.q);RP best;size_t l=0;
  while(p){
   if(p->right){const RadixU*u=p->right.get();size_t k=0;while(u){
    for(int j=0;j<4;j++)if(u->rules[j]&&(!(j&1)||l==s.l.size())&&(!(j&2)||k==s.u.size())&&(!best||u->rules[j]->n>best->n))best=u->rules[j];
    u=descend(u,s.u,k,width);
   }}
   p=descend(p,s.l,l,width);
  }
  return best;
 }
 void add(RP r){
  RadixL*p=ensure(&roots.at(r->a.q),r->a.l);if(!p->right)p->right=make_unique<RadixU>();
  RadixU*u=ensure(p->right.get(),r->a.u);auto&slot=u->rules[int(r->cl)+2*int(r->cu)];
  if(!slot){++count;slot=move(r);}
  else if(r->n>slot->n)slot=move(r);
  else if(r->n==slot->n)slot->level=max(slot->level,r->level);
 }
};

#ifndef BB6_RADIX_CORE_ONLY
struct GlobalAdaptive{
 RadixCache bank,bases;
 vector<uint64_t>calls,misses;vector<size_t>ks;bool h369;size_t cap;Writer& writer;
 GlobalAdaptive(vector<size_t> widths,bool h,size_t cap,Writer& w):calls(widths.size()+1),misses(widths.size()+1),ks(widths),h369(h),cap(cap),writer(w){}
 RP query(size_t k,const S&s){
  ++calls[k];
  if(k==0){if(auto r=bases.lookup(s))return r;++misses[k];auto r=base(s,h369);writer.base(r);bases.add(r);return r;}
  size_t width=ks[k-1];RP r=bank.lookup(s,width);
  // A return or terminal guard is complete, irrespective of creation level.
  // Otherwise extend a smaller-level patch, rather than storing duplicates.
  if(r&&(r->level>=k||r->terminal||r->b.q==A))return r;
  ++misses[k];S t=s;vector<uint64_t> kids;
  if(!r)r=query(k-1,t);
  t=applyRule(*r,t);if(writer.out.is_open())kids.push_back(r->id);
  for(size_t ops=1;ops<100000&&!r->terminal&&t.q!=A;ops++){
   RP child=query(k-1,t);RP rr=compose(r,child);
   if(rr->a.l.size()>width||rr->a.u.size()>width)break;
   t=applyRule(*child,t);r=move(rr);if(writer.out.is_open())kids.push_back(child->id);
  }
  writer.seq(r,kids);r->level=max(r->level,k);
  if(bank.count<cap)bank.add(r);return r;
 }
};
int main(int argc,char**argv){
 bool h=argc>1&&string(argv[1])=="369";
 int goal=argc>2?atoi(argv[2]):1000;
 size_t cap=argc>3?stoull(argv[3]):2000000;
 vector<size_t> ks;
 if(argc>4){string s=argv[4];for(size_t p=0;p<s.size();){size_t e=s.find(',',p);ks.push_back(stoull(s.substr(p,e-p)));if(e==string::npos)break;p=e+1;}}
 else for(size_t k=4;k<=4*size_t(max(goal,1))+4;k+=4)ks.push_back(k);
 if(ks.empty()||ks.front()<2||!is_sorted(ks.begin(),ks.end()))throw runtime_error("invalid widths");
 Writer writer(argc>5?argv[5]:"");GlobalAdaptive pow(ks,h,cap,writer);S s{A,"",""};Z n=0,c=0;int r=0;uint64_t jumps=0;
 auto start=chrono::steady_clock::now();
 while(r<goal){
  size_t k=lower_bound(ks.begin(),ks.end(),max(s.l.size(),s.u.size()))-ks.begin()+1;if(k>ks.size())k=ks.size();
  auto a=pow.query(k,s);s=applyRule(*a,s);writer.root(a,s);n+=a->n;c+=a->c;++jumps;
  if(contains(*a)){cout<<"LOOP PATCH "<<n<<" "<<c<<endl;break;}
  if(a->terminal){cout<<"HALT "<<n<<" "<<c<<" "<<s.l<<" "<<s.u<<endl;break;}
  if(s.q==A){++r;cout<<"A "<<r<<" "<<n<<" "<<c<<" "<<s.l<<" "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
 }
 cerr<<"jumps "<<jumps<<" bank "<<pow.bank.count<<" bases "<<pow.bases.count<<endl;
 for(size_t i=0;i<pow.calls.size();++i)if(pow.calls[i]>1)cerr<<i<<": "<<pow.calls[i]<<" "<<pow.misses[i]<<endl;
}

#endif
