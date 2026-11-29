#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
struct Param {int width,depth,cut,mod;};
struct Edge {int bit,src;};
struct Wait {int q,other;};
struct State {int qa,l,r;};
struct Node {u16string key; array<int,2> delta{-1,-1}; vector<Edge> pred;vector<Wait> wait;};
struct Graph {
 Param p;vector<Node> nodes;unordered_map<u16string,int> ids;
 Graph(Param p):p(p){intern(u16string(2,0));nodes[0].delta[0]=0;nodes[0].pred.push_back({0,0});}
 int intern(u16string s){auto it=ids.find(s);if(it!=ids.end())return it->second;int n=nodes.size();ids.emplace(s,n);nodes.push_back({move(s)});return n;}
 int push(int i,int b){if(nodes[i].delta[b]>=0)return nodes[i].delta[b];u16string s=nodes[i].key;int k=(unsigned int)s[0],v=(unsigned int)s[1];v=(v<<1)|b;k++;
  if(k==p.width){s[0]=s[1]=0;if(s.size()>2&&(unsigned int)s[2]==v){int c=(unsigned int)s[3];s[3]=c<p.cut+p.mod-1?c+1:p.cut;}else {s.insert(2,1,char16_t(v));s.insert(3,1,1);if((int)s.size()>2+2*p.depth)s.resize(2+2*p.depth);}}
  else{s[0]=k;s[1]=v;}
  int j=intern(move(s));nodes[i].delta[b]=j;nodes[j].pred.push_back({b,i});return j;}
};
using Table=array<int,12>;
Table parse(string s){s.erase(remove(s.begin(),s.end(),'_'),s.end());assert(s.size()==36);Table p;for(int i=0;i<12;i++)p[i]=s[i*3]=='-'?-1:12*(s[i*3]-'0')+6*(s[i*3+1]=='R')+s[i*3+2]-'A';return p;}
struct Proof {
 Graph l,r;vector<State> work;unordered_set<uint64_t> seen;int cap;bool failed=false;
 Proof(Param p,Param q,int cap):l(p),r(q),cap(cap){add(0,0,0);}
 void add(int qa,int l,int r){if(failed)return;if(l>=1<<21||r>=1<<21){failed=true;return;}uint64_t key=((uint64_t)qa<<42)|((uint64_t)l<<21)|r;if(seen.insert(key).second){if((int)seen.size()>cap){failed=true;return;}work.push_back({qa,l,r});}}
 void notify(bool isR,int dst,int bit,int src){auto &g=isR?r:l;for(auto w:g.nodes[dst].wait){if(isR)add(2*w.q+bit,w.other,src);else add(2*w.q+bit,src,w.other);}}
 int push(bool isR,int src,int b){auto &g=isR?r:l;bool fresh=g.nodes[src].delta[b]<0;int j=g.push(src,b);if(fresh)notify(isR,j,b,src);return j;}
 void pop(bool isR,int i,int q,int other){auto &g=isR?r:l;g.nodes[i].wait.push_back({q,other});for(auto e:g.nodes[i].pred){if(isR)add(2*q+e.bit,other,e.src);else add(2*q+e.bit,e.src,other);}}
 bool solve(const Table&p){for(size_t i=0;i<work.size()&&!failed;i++){auto s=work[i];int t=p[s.qa];if(t<0)return false;int b=t/12,q=t%6;if(t%12>=6){int a=push(false,s.l,b);pop(true,s.r,q,a);}else{int a=push(true,s.r,b);pop(false,s.l,q,a);}}return !failed;}
 void emit(const string &filename){ofstream f(filename);auto graph=[&](Graph &g){f<<"{\"delta\":[";bool first=true;for(auto&n:g.nodes)for(int d:n.delta){if(!first)f<<',';first=false;f<<max(0,d);}f<<"],\"incoming\":[";first=true;for(auto&n:g.nodes){if(!first)f<<',';first=false;f<<'[';bool efirst=true;for(auto e:n.pred){if(!efirst)f<<',';efirst=false;f<<'['<<e.bit<<','<<e.src<<']';}f<<']';}f<<"]}";};f<<"{\"left\":";graph(l);f<<",\"right\":";graph(r);f<<",\"states\":[";bool first=true;for(auto s:work){if(!first)f<<',';first=false;f<<'['<<s.qa<<','<<s.l<<','<<s.r<<']';}f<<"]}\n";}
};
int main(int argc,char**argv){if(argc!=7&&argc!=11){cerr<<"table width depth cut mod [right-width depth cut mod]\n";return 2;}string t=argv[1];Param p{stoi(argv[2]),stoi(argv[3]),stoi(argv[4]),stoi(argv[5])};Param q=argc==11?Param{stoi(argv[6]),stoi(argv[7]),stoi(argv[8]),stoi(argv[9])}:p;Proof x(p,q,400000);if(x.solve(parse(t))){cout<<"yes "<<x.work.size()<<' '<<x.l.nodes.size()<<' '<<x.r.nodes.size()<<'\n';x.emit(argv[argc-1]);return 0;}return 1;}
