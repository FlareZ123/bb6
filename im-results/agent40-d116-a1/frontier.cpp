// Exact primitive frontier census for the D116 final A1-hole literal.
// Build: g++ -O3 -std=c++17 frontier.cpp -o frontier
// Run: ./frontier 30000000
#include <iostream>
#include <vector>
#include <algorithm>
#include <map>
#include <string>
using namespace std;
struct T{int w,d,q;};
int main(int argc,char**argv){
 long long N=argc>1?stoll(argv[1]):30000000;
 const T m[12]={{1,1,1},{0,0,-1},{1,1,2},{1,1,4},{0,1,3},{1,-1,3},{0,-1,3},{1,-1,4},{1,1,5},{0,-1,4},{0,1,2},{0,1,0}};
 vector<unsigned char> tape(2*N/20+100000,0);
 vector<int> h(tape.size());vector<int> touched; int c=tape.size()/2,p=c,q=0,lo=p,hi=p,mx=0;
 long long epochs=0,begin=0,maxt=0,maxlen=0;map<int,long long> dist;
 for(long long t=0;t<N;t++){
  T a=m[2*q+tape[p]];if(a.q<0){cout<<"HOLE "<<t<<endl;return 1;}
  tape[p]=a.w;int next=p+a.d,b=min(p,next);
  if(b<0||b>=int(h.size())||next<0||next>=int(tape.size())){cout<<"TAPE BOUND "<<t<<endl;return 2;}
  if(!h[b])touched.push_back(b);h[b]++;
  p=next;q=a.q;hi=max(hi,p);
  if(p<lo){
   if(q!=4){cout<<"NON-E "<<t+1<<" "<<q<<endl;return 3;}
   if(epochs){
    int local=0;for(int x:touched){local=max(local,h[x]);h[x]=0;}
    dist[local]++;maxlen=max(maxlen,(long long)(hi-lo+1));
    if(local>mx){mx=local;maxt=t+1;cout<<"RECORD "<<mx<<" time "<<maxt<<" epoch "<<epochs<<" duration "<<t+1-begin<<" span "<<hi-lo+1<<endl;}
   }else for(int x:touched)h[x]=0;
   touched.clear();epochs++;begin=t+1;lo=p;
  }
 }
 cout<<"END steps "<<N<<" frontiers "<<epochs<<" max_history "<<mx<<" max_span "<<maxlen<<" state "<<q<<" min "<<lo-c<<" max "<<hi-c<<endl;
 for(auto [k,v]:dist)cout<<k<<" "<<v<<endl;
}
