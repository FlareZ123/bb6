// Cross-sibling FAR discovery from positive machine/DFA witness TSVs.
// All output is untrusted until emit_far.py and Lean independently accept it.
#define main raw54_census_main
#include "../oneRD_pruned_far.cpp"
#undef main
#include <set>
#include <sstream>
#include <numeric>
struct Seed{Table t;D d;bool rev;string key;};
int dist(const Table&a,const Table&b){int z=0;for(int i=0;i<12;i++)if(a[i]!=b[i])z+=(a[i]<0||b[i]<0)?2:1;return z;}
string code(const D& d){string s;for(int i:d)s+=i<10?'0'+i:'a'+i-10;return s;}
int main(int argc,char**argv){
 if(argc!=4){cerr<<"usage: reuse_far BASE_TSV OPEN_TXT OUTPUT_TSV\n";return 2;}
 ifstream base(argv[1]),todo(argv[2]);ofstream out(argv[3]);
 if(!base||!todo||!out)return 2;
 vector<Seed> seeds;set<pair<string,bool>> known;string t,raw,ln;int r,d;
 while(getline(base,ln)){
  istringstream s(ln);if(!(s>>t>>r>>d>>raw))continue;
  D a;for(char c:raw)a.push_back(c<='9'?c-'0':c-'a'+10);
  assert(d>0&&a.size()==size_t(2*d)&&a[0]==0&&d<=21);
  for(int x:a)assert(x>=0&&x<d);
  seeds.push_back({parse(t),a,bool(r),raw});
 }
 vector<pair<D,bool>> bank;
 for(auto&s:seeds)if(known.insert({s.key,s.rev}).second)bank.push_back({s.d,s.rev});
 int i=0,found=0,reused=0;
 while(todo>>t){
  Table p=parse(t);D result;bool rev=false;string how;
  for(auto&[a,r]:bank)if(far(p,a,r)){result=a;rev=r;how="reuse";reused++;break;}
  if(result.empty()){
   vector<int> rank(seeds.size());iota(rank.begin(),rank.end(),0);
   sort(rank.begin(),rank.end(),[&](int a,int b){return dist(p,seeds[a].t)<dist(p,seeds[b].t);});
   set<pair<string,bool>> tried;int n=0;
   for(int j:rank){
    auto&s=seeds[j];if(!tried.insert({s.key,s.rev}).second)continue;
    if(n++>=24)break;
    D a=s.d;int d=a.size()/2;
    // The fixed blank self-loop is immutable.
    for(int k=1;k<2*d&&result.empty();k++){
     int old=a[k];for(int x=0;x<d;x++)if(x!=old){
      a[k]=x;if(far(p,a,s.rev)){result=a;rev=s.rev;how="mut1";break;}
     }
     a[k]=old;
    }
    if(!result.empty())break;
   }
  }
  if(!result.empty()){
   string c=code(result);out<<t<<'\t'<<rev<<'\t'<<result.size()/2<<'\t'<<c<<'\t'<<how<<"\t0\n";out.flush();
   seeds.push_back({p,result,rev,c});
   if(known.insert({c,rev}).second)bank.push_back({result,rev});
   found++;
  }
  i++;if(i%100==0)cerr<<i<<' '<<found<<' '<<reused<<" bank="<<bank.size()<<'\n';
 }
 cerr<<"done "<<i<<' '<<found<<' '<<reused<<'\n';
}
