// Exact E-frontier crossing row collector for 1RB---_1RC1RE_0RD1LD_0LD1LE_1RF0LE_0RC0RA.
// g++ -O3 -std=c++17 frontier.cpp -o /tmp/d116-frontier
// /tmp/d116-frontier 100000000 /tmp/d116
#include <iostream>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <string>
#include <fstream>
#include <algorithm>
#include <cstdint>
using namespace std;
struct T{int w,d,q;};
struct Row {int l,r,x,y;};
int main(int argc,char**argv){
 long long N=argc>1?stoll(argv[1]):100000000;
 string out=argc>2?argv[2]:"/tmp/d116";
 const T m[12]={{1,1,1},{0,0,-1},{1,1,2},{1,1,4},{0,1,3},{1,-1,3},{0,-1,3},{1,-1,4},{1,1,5},{0,-1,4},{0,1,2},{0,1,0}};
 const int S=2000000,c=S/2;
 vector<unsigned char> tape(S,0),init(S,0);
 vector<int> stamp(S,-1);vector<string> hist(S);
 int p=c,q=0,lo=p,hi=p,localhi=p,epoch=0,maxhist=0;
 unordered_map<string,int> ids;vector<string> histories;
 auto id=[&](const string&s){auto it=ids.find(s);if(it!=ids.end())return it->second;int i=histories.size();histories.push_back(s);ids[s]=i;return i;};
 int empty=id(""),ext=id("EE");
 unordered_set<uint64_t> rows;vector<Row> rr;
 auto add=[&](int l,int x,int y,int r){uint64_t k=(uint64_t(l)<<34)|(uint64_t(r)<<2)|(x<<1)|y;if(rows.insert(k).second)rr.push_back({l,r,x,y});};
 add(empty,0,0,empty);add(empty,1,1,empty);
 ofstream words(out+".words");
 for(long long t=0;t<N;t++){
  T a=m[2*q+tape[p]];
  if(a.q<0){cout<<"HOLE "<<t<<endl;return 1;}
  if(stamp[p]!=epoch){stamp[p]=epoch;init[p]=tape[p];}
  tape[p]=a.w;int next=p+a.d,b=min(p,next);
  if(b<0||b>=S||next<0||next>=S){cout<<"TAPE BOUND "<<t<<endl;return 2;}
  hist[b].push_back(char('A'+a.q));
  p=next;q=a.q;hi=max(hi,p);localhi=max(localhi,p);
  if(p<lo){
   if(q!=4){cout<<"NON-E "<<t+1<<" "<<q<<endl;return 3;}
   if(epoch){
    int local=0;
    for(int j=lo;j<=localhi;j++){
     int l=j==lo?ext:id(hist[j-1]),r=id(hist[j]);
     if(j==lo&&hist[j-1]!="E"){cout<<"bad exterior "<<hist[j-1]<<endl;return 4;}
     if(stamp[j]!=epoch){if(l!=empty||r!=empty){cout<<"unvisited history "<<j<<endl;return 5;}add(l,tape[j],tape[j],r);}
     else add(l,init[j],tape[j],r);
     local=max(local,max((int)hist[j-1].size(),(int)hist[j].size()));
    }
    if(local>maxhist){maxhist=local;cout<<"RECORD "<<maxhist<<" time "<<t+1<<" epoch "<<epoch<<" unique "<<histories.size()<<" rows "<<rr.size()<<endl;}
   }
   for(int j=p;j<=localhi;j++)hist[j].clear();
   int end=hi;while(end>p&&!tape[end])end--;
   for(int j=p;j<=end;j++)words<<char('0'+tape[j]);words<<'\n';
   epoch++;lo=p;localhi=p;
  }
 }
 ofstream f(out+".rows");
 f<<histories.size()<<" "<<rr.size()<<" "<<epoch<<"\n";
 for(auto&s:histories)f<<(s.empty()?"-":s)<<"\n";
 for(auto&r:rr)f<<r.l<<" "<<r.x<<" "<<r.y<<" "<<r.r<<"\n";
 cout<<"END steps "<<N<<" frontiers "<<epoch<<" unique "<<histories.size()<<" rows "<<rr.size()<<" max_history "<<maxhist<<" state "<<q<<" min "<<lo-c<<" max "<<hi-c<<endl;
}
