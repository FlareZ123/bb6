// Exact first-hole cut discovery with sparse paths to certified bounded leaves.
// The scanner and this search are untrusted; Lean checks every emitted Cut node.
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <cstdlib>
#include <unordered_set>
#include <unordered_map>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include "side_scan.hpp"
using namespace std;
using Table = array<int,12>;
using Res = side_scan::Result;
side_scan::Scanner scanner;
int limit = 500;
struct ExternalCycle { Table table; int entry; int period; int right; int boundary; };
vector<Table> targets;
// Injective 60-bit key: twelve slots, each encoded in five bits as -1 -> 0,
// moves 0..23 -> 1..24. Preserve first-target indexing for duplicate tables.
unordered_map<uint64_t,int> targetIndex;
uint64_t tableKey(const Table& p){
 uint64_t k=0;
 for(int x:p)k=(k<<5)|uint64_t(x+1);
 return k;
}
vector<ExternalCycle> externalCycles;
array<uint64_t,6> counts{};
array<uint64_t,6> masses{};
int encode(char w,char r,char q){return (w-'0')*12+(r=='R')*6+(q-'A');}
string decode(int a){return a<0?"---":string(1,char('0'+a/12))+char(a%12>=6?'R':'L')+char('A'+a%6);}
Table parse(string s){
 string compact;
 for(char c:s)if(c!='_'&&!isspace(static_cast<unsigned char>(c)))compact+=c;
 if(compact.size()!=36)throw runtime_error("parent table must contain exactly 12 three-character slots");
 Table p{};
 for(int i=0;i<12;i++){string slot=compact.substr(3*i,3);p[i]=slot=="---"?-1:encode(slot[0],slot[1],slot[2]);}
 return p;
}
string show(const Table&p){string s;for(int a:p)s+=decode(a);return s;}
int mask(const Table&p){
 int seen=1,todo=1;
 while(todo){int q=__builtin_ctz(static_cast<unsigned>(todo));todo&=todo-1;
  for(int a=0;a<2;a++){int x=p[q*2+a];if(x<0)return 0;int d=1<<(x%6);todo|=d&~seen;seen|=d;}}
 return seen;
}
// Optional native compact witness for a known prefix into a closed set.
// The encoded natural is independently checked by Agent46StateClosure.
bool useLateState = std::getenv("BB6_LATE_STATE") != nullptr;
// Optional cheap proof-candidate checks at the terminal depth boundary.
// A boundary query is never expanded; only an independently checked leaf may close.
bool scanDepthBoundary = std::getenv("BB6_SCAN_DEPTH_BOUNDARY") != nullptr;
int lateMask(const Table&p){
 int m=63;
 for(;;){
  int next=m;
  for(int q=0;q<6;q++)if(m&(1<<q)){
   for(int a=0;a<2;a++){
    int x=p[2*q+a];
    if(x<0||!(m&(1<<(x%6)))){next&=~(1<<q);break;}
   }
  }
  if(next==m)break;
  m=next;
 }
 if(!m)return 0;
 unordered_set<int> ones;
 int q=0,h=0;
 for(int n=0;n<=min(limit,1000000);n++){
  if(m&(1<<q))return 64*n+m;
  int x=p[2*q+int(ones.count(h)!=0)];
  if(x<0)return 0;
  if(x/12)ones.insert(h);else ones.erase(h);
  h+=x%12>=6?1:-1;
  q=x%6;
 }
 return 0;
}
bool extends(const Table&p,const Table&t){
 for(int i=0;i<12;i++)if(p[i]>=0&&p[i]!=t[i])return false;
 return true;
}
int exactTarget(const Table&p){
 auto it=targetIndex.find(tableKey(p));
 return it==targetIndex.end()?-1:it->second;
}
bool hasTargetBelow(const Table&p){
 for(const auto&t:targets)if(extends(p,t))return true;
 return false;
}
void readTargets(const string&path){
 if(path=="-")return;
 ifstream in(path);if(!in)throw runtime_error("cannot open target table file");
 string line;while(getline(in,line)){if(line.find_first_not_of(" \t\r\n")==string::npos)continue;Table p=parse(line);targetIndex.emplace(tableKey(p),int(targets.size()));targets.push_back(p);}
}
int exactExternalCycle(const Table&p){
 for(int i=0;i<(int)externalCycles.size();i++)if(p==externalCycles[i].table)return i;
 return -1;
}
void readCycles(const string&path){
 if(path=="-")return;
 ifstream in(path);if(!in)throw runtime_error("cannot open external cycle file");
 string table;int entry,period,right,boundary;
 while(in>>table>>entry>>period>>right>>boundary){
  if(period<=0||(right!=0&&right!=1))throw runtime_error("invalid external cycle witness");
  externalCycles.push_back({parse(table),entry,period,right,boundary});
 }
}
uint64_t pow25(int n){uint64_t p=1;while(n--)p*=25;return p;}
ofstream out,open_out,diagnostics_out;
void emit(const Table&p,int cut,Res a,int holes,uint64_t mult){
 if(a.typ<0||a.typ>=6)throw runtime_error("invalid result tag");
 counts[a.typ]++;
 if(a.typ==4)masses[4]+=mult*pow25(holes-1);
 else if(a.typ!=5)masses[a.typ]+=mult*pow25(holes);
 out<<show(p)<<' '<<cut<<' '<<a.typ<<' '<<a.n<<' '<<a.s<<' '<<a.e<<' '<<a.k<<' '<<a.dir<<' '<<a.b<<'\n';
 if(a.typ==0)open_out<<show(p)<<'\n';
}
void unresolved(const Table&p,int cut,int holes,uint64_t mult,const string&reason,int depth,int targetDepth){
 emit(p,cut,{0,0,0,0,0,0,0},holes,mult);
 diagnostics_out<<reason<<'\t'<<show(p)<<'\t'<<cut<<'\t'<<holes<<'\t'<<limit<<'\t'<<depth<<'\t'<<targetDepth<<'\n';
}
void build(Table p,int cut,int holes,int depth,int targetDepth,uint64_t mult){
 int target=exactTarget(p);
 if(target>=0){emit(p,cut,{5,target,0,0,0,0,0},holes,mult);return;}
 int cycle=exactExternalCycle(p);
 if(cycle>=0){
  const auto&c=externalCycles[cycle];
  emit(p,cut,{2,0,0,c.entry,c.period,c.right,c.boundary},holes,mult);
  return;
 }
 const bool atDepthBoundary = depth==0&&(targetDepth==0||!hasTargetBelow(p));
 if(atDepthBoundary&&!scanDepthBoundary){unresolved(p,cut,holes,mult,targetDepth==0?"depth_cut":"target_prune",depth,targetDepth);return;}
 if(int m=mask(p)){emit(p,cut,{3,m,0,0,0,0,0},holes,mult);return;}
 if(useLateState){if(int m=lateMask(p)){emit(p,cut,{3,m,0,0,0,0,0},holes,mult);return;}}
 Res a=scanner.run(p,limit);
 if(a.typ==2){emit(p,cut,a,holes,mult);return;}
 if(a.typ==0){unresolved(p,cut,holes,mult,"scanner_horizon",depth,targetDepth);return;}
 if(holes==1){emit(p,cut,a,holes,mult);return;}
 if(atDepthBoundary){unresolved(p,cut,holes,mult,targetDepth==0?"depth_cut":"target_prune",depth,targetDepth);return;}
 a.typ=4;emit(p,cut,a,holes,mult);
 for(int q=0;q<=min(cut,5);q++)for(int w=0;w<2;w++)for(int r=0;r<2;r++){
  Table child=p;child[a.s]=12*w+6*r+q;
  int childCut=max(cut,q+1);
  uint64_t factor=(q==cut?uint64_t(6-cut):uint64_t(1));
  if(depth>0)build(child,childCut,holes-1,depth-1,targetDepth,mult*factor);
  else if(targetDepth>0&&hasTargetBelow(child))
    build(child,childCut,holes-1,0,targetDepth-1,mult*factor);
  else unresolved(child,childCut,holes-1,mult*factor,targetDepth==0?"depth_cut":"target_prune",0,targetDepth);
 }
}
int main(int argc,char**argv){
 if(argc!=8){cerr<<"usage: discover TABLE CUT LIMIT DEPTH TARGETS_FILE CYCLES_FILE PREFIX\n";return 2;}
 try{
  Table p=parse(argv[1]);int cut=stoi(argv[2]);limit=stoi(argv[3]);int depth=stoi(argv[4]);
  readTargets(argv[5]);readCycles(argv[6]);string prefix=argv[7];
  int holes=count(p.begin(),p.end(),-1);
  if(cut<1||cut>6||limit<1||depth<0||holes<1)throw runtime_error("invalid cut, limit, depth, or hole count");
  out.open(prefix+".tsv");open_out.open(prefix+".open");diagnostics_out.open(prefix+".diagnostics.tsv");
  if(!out||!open_out||!diagnostics_out)throw runtime_error("cannot open output files");
  diagnostics_out<<"reason\ttable\tcut\tholes\tsearch_limit\tdepth_remaining\ttarget_depth_remaining\n";
  build(p,cut,holes,depth,targets.empty()?0:20,1);out.close();open_out.close();diagnostics_out.close();
  cout<<"parent "<<show(p)<<"\ncut "<<cut<<" holes "<<holes<<"\ncounts";
  for(auto x:counts)cout<<' '<<x;cout<<"\nmasses";for(auto x:masses)cout<<' '<<x;cout<<"\n";
 }catch(const exception&e){cerr<<"discovery error: "<<e.what()<<"\n";return 1;}
 return 0;
}
