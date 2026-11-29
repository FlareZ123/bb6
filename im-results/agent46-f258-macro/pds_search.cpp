#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Macro{string li,ri,lo,ro;int s,t;};
static const vector<Macro> macros={
 {"","1","0","",0,0},{"","010","101","",0,0},
 {"","011","01","0",0,1},{"","001","11","1",0,1},
 {"","0000","011","0",0,1},{"1","","","1",1,1},
 {"011","","","101",1,1},{"010","","0","01",1,1},
 {"00","","1","1",1,0}};
struct Rule{int p,a,q;string v; bool operator<(const Rule& x)const{return tie(p,a,q,v)<tie(x.p,x.a,x.q,x.v);}};
struct PDS{
 int n;vector<array<U,2>> edges;vector<Rule> rules;map<pair<int,string>,int> trie;U finals=0;
 explicit PDS(int ctr):n(ctr),edges(ctr,{0,0}){}
 int add(){if(n>=64)throw runtime_error("too many NFA states");edges.push_back({0,0});return n++;}
 void edge(int p,int b,int q){edges[p][b]|=U(1)<<q;}
 void add_rule(int p,string u,int q,string v){
  if(u.empty()) {for(char b='0';b<='1';b++)rules.push_back({p,b-'0',q,v+b});return;}
  int x=p;string prefix;
  for(int i=0;i+1<int(u.size());i++){
   prefix+=u[i];auto k=make_pair(p,prefix);auto it=trie.find(k);int y;
   if(it==trie.end()){y=add();trie[k]=y;edge(x,u[i]-'0',y);}else y=it->second;
   x=y;
  }
  rules.push_back({x,u.back()-'0',q,v});
 }
 U forward(U s,int b)const{U out=0;while(s){int x=__builtin_ctzll(s);s&=s-1;out|=edges[x][b];}return out;}
 U follow(U s,const string& w)const{for(char b:w){s=forward(s,b-'0');if(!s)break;}return s;}
 U pre(U s,int b)const{U out=0;for(int i=0;i<n;i++)if(edges[i][b]&s)out|=U(1)<<i;return out;}
 U pad()const{U s=finals;while(true){U t=s|pre(s,0);if(t==s)return s;s=t;}}
 bool bad_seed(int q,const string& w)const{return (follow(U(1)<<q,w)&pad())!=0;}
 bool saturate(int seed,const string& w){
  sort(rules.begin(),rules.end());rules.erase(unique(rules.begin(),rules.end(),[](const Rule&a,const Rule&b){return !(a<b)&&!(b<a);}),rules.end());
  for(;;){bool changed=false;for(auto &r:rules){U old=edges[r.p][r.a],out=follow(U(1)<<r.q,r.v);edges[r.p][r.a]|=out;changed|=old!=edges[r.p][r.a];}
   if(bad_seed(seed,w))return false;
   if(!changed)return true;
  }
 }
};
using DFA=vector<array<int,2>>;
int word(const DFA&d,const string&w,int x){for(auto i=w.rbegin();i!=w.rend();++i)x=d[x][*i-'0'];return x;}
struct Cert{DFA left,right;vector<tuple<int,int,int>> states;int nfa=0;};
void print_dfa(ostream&os,const DFA&d){os<<'[';for(int i=0;i<int(d.size());i++){if(i)os<<',';os<<'['<<d[i][0]<<','<<d[i][1]<<']';}os<<']';}
void print_cert(ostream&os,const Cert&c){os<<"{\"left\":";print_dfa(os,c.left);os<<",\"right\":";print_dfa(os,c.right);os<<",\"states\":[";bool first=true;for(auto [q,l,r]:c.states){if(!first)os<<',';first=false;os<<'['<<q<<','<<l<<','<<r<<']';}os<<"],\"nfa\":"<<c.nfa<<"}\n";}
bool find_cert(const DFA&d,bool abstract_left,Cert&c){
 int n=d.size();PDS p(2*n);auto ctrl=[&](int q,int x){return q*n+x;};
 // Fixed side uses exact prefix-replacement pushdown rules. The abstract side
 // enumerates all possible tail states and updates its summary exactly.
 for(auto& a:macros)for(int x=0;x<n;x++){
  const string &ai=abstract_left?a.li:a.ri,&ao=abstract_left?a.lo:a.ro;
  const string &ei=abstract_left?a.ri:a.li,&eo=abstract_left?a.ro:a.lo;
  p.add_rule(ctrl(a.s,word(d,ai,x)),ei,ctrl(a.t,word(d,ao,x)),eo);
 }
 int sink=p.add();p.finals|=U(1)<<sink;p.edge(sink,0,sink);p.edge(sink,1,sink);
 if(abstract_left){int a=p.add(),b=p.add(),e=p.add();p.edge(a,0,b);p.edge(b,0,e);p.edge(e,1,sink);for(int i=0;i<n;i++)p.edge(ctrl(0,i),0,a);}
 else{set<int> bad;for(int i=0;i<n;i++)bad.insert(word(d,"0001",i));for(int x:bad){int q=ctrl(0,x);p.edge(q,0,sink);p.edge(q,1,sink);p.finals|=U(1)<<q;}}
 int seed=ctrl(1,abstract_left?word(d,"011",0):0);string seed_word=abstract_left?"0":"011";
 if(!p.saturate(seed,seed_word))return false;
 U blank=p.pad();assert(p.pre(blank,0)==blank);
 vector<U> ss{blank};unordered_map<U,int> idx{{blank,0}};DFA exact;
 for(size_t i=0;i<ss.size();i++){
  if(ss.size()>100000)throw runtime_error("too many determinized states");array<int,2> row;
  for(int b=0;b<2;b++){U x=p.pre(ss[i],b);auto [it,ins]=idx.emplace(x,ss.size());if(ins)ss.push_back(x);row[b]=it->second;}exact.push_back(row);
 }
 c.left=abstract_left?d:exact;c.right=abstract_left?exact:d;c.nfa=p.n;
 for(int q=0;q<2;q++)for(int i=0;i<n;i++)for(int j=0;j<int(ss.size());j++)if(!(ss[j]&(U(1)<<ctrl(q,i))))c.states.emplace_back(q,abstract_left?i:j,abstract_left?j:i);
 return true;
}
long long tested=0;bool found=false;int target=0;DFA d;bool orient=true;int limit=0;
void dfs(int pos,int mx){
 if(found)return;
 if(pos==2*target){if(mx!=target-1)return;tested++;Cert c;try{if(find_cert(d,orient,c)){found=true;cerr<<"FOUND n="<<target<<" tested="<<tested<<" L="<<c.left.size()<<" R="<<c.right.size()<<" pairs="<<c.states.size()<<"\n";print_cert(cout,c);}}catch(const runtime_error&e){cerr<<e.what()<<"\n";found=true;}if(tested%10000==0)cerr<<"tested "<<tested<<"\n";if(limit && tested>=limit)found=true;return;}
 if(pos/2>mx)return;
 for(int x=0;x<=min(mx+1,target-1);x++){d[pos/2][pos%2]=x;dfs(pos+1,max(mx,x));if(found)return;}
}
int main(int argc,char**argv){target=stoi(argv[1]);orient=string(argv[2])=="L";if(argc>3)limit=stoi(argv[3]);d.resize(target);d[0][0]=0;auto st=chrono::steady_clock::now();dfs(1,0);cerr<<"n="<<target<<" orient="<<argv[2]<<" tested="<<tested<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}
