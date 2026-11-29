// Untrusted witness generator. Every macro is independently checked by HierBlock.lean.
// Build: g++ -std=c++20 -O3 hierarchical_replay.cpp -o hierarchical_replay
// Usage: hierarchical_replay OUTPUT [INPUT]
// INPUT: width (power of two), head offset (0-based), state (0..5), steps,
// followed by width bits in increasing physical address order.
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Key { int q,h; string w; auto operator<=>(const Key&) const = default; };
struct Node { Key in,out; long long cost; vector<int> children; };
vector<Node> nodes;
map<Key,int> cache;
vector<char> tape;
int q,h;
long long step,limit;
Key key(int base,int len){ return {q,h-base,string(tape.begin()+base,tape.begin()+base+len)}; }
int replay(int base,int len){
  Key k=key(base,len);
  auto it=cache.find(k);
  if(it!=cache.end()){
    const Node &r=nodes[it->second];
    if(r.cost<=limit-step){
      copy(r.out.w.begin(),r.out.w.end(),tape.begin()+base);
      q=r.out.q;h=base+r.out.h;step+=r.cost;
      return it->second;
    }
  }
  long long start=step; vector<int> children;
  while(h>=base&&h<base+len&&step<limit){
    if(len==1){
      static const string rules="1RB0RC0LA0LC1LD0RB1LE---1RF0LB1RA0RF";
      int i=6*q+3*tape[h];
      if(rules[i]=='-') throw runtime_error("undefined transition at step "+to_string(step));
      tape[h]=rules[i]-'0';h+=rules[i+1]=='L'?-1:1;q=rules[i+2]-'A';++step;
    }else{
      int half=len/2;
      children.push_back(replay(base+(h>=base+half?half:0),half));
    }
  }
  int id=nodes.size();
  nodes.push_back({move(k),key(base,len),step-start,move(children)});
  // Only complete exits can be reused regardless of the remaining budget.
  if(h<base||h>=base+len)cache.emplace(nodes[id].in,id);
  return id;
}
int main(int argc,char**argv){
  if(argc<2||argc>3)throw runtime_error("usage: hierarchical_replay OUTPUT [INPUT]");
  int width=2048;
  if(argc==3){
    ifstream f(argv[2]);string w;
    if(!(f>>width>>h>>q>>limit>>w)||width<=0||(width&(width-1))||h<0||h>=width||q<0||q>=6||limit<=0||w.size()!=size_t(width))throw runtime_error("invalid input");
    for(char c:w){if(c!='0'&&c!='1')throw runtime_error("invalid bit");tape.push_back(c-'0');}
  }else{
    string w="0259986619866586596659965930C330C338619";
    q=1;h=152;limit=22213032;tape.resize(width);
    for(int i=0;i<(int)w.size();++i){int x=stoi(w.substr(i,1),nullptr,16);for(int j=0;j<4;++j)tape[h+3-4*i-j]=(x>>(3-j))&1;}
  }
  int root=replay(0,width);
  if(step!=limit)throw runtime_error("root exited before step limit at "+to_string(step));
  if(argc==2&&(q!=1||h!=1692))throw runtime_error("unexpected pump exit");
  ofstream f(argv[1]);if(!f)throw runtime_error("cannot write DAG");
  map<int,long long> counts,edges;
  for(const auto&n:nodes){
    int size=n.in.w.size();++counts[size];edges[size]+=n.children.size();
    f<<size<<' '<<n.in.q<<' '<<n.in.h<<' ';for(char c:n.in.w)f<<int(c);
    f<<' '<<n.out.q<<' '<<n.out.h<<' ';for(char c:n.out.w)f<<int(c);
    f<<' '<<n.cost<<' '<<n.children.size();for(int j:n.children)f<<' '<<j;f<<'\n';
  }
  for(auto [n,c]:counts)cerr<<n<<" nodes "<<c<<" edges "<<edges[n]<<'\n';
  cerr<<"total "<<nodes.size()<<" root "<<root<<" final q "<<q<<" offset "<<h<<" steps "<<step<<'\n';
}
