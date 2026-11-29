#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <string>
#include <vector>
using namespace std;
using Table=array<int,12>;
struct Witness{int entry,period;bool right;int boundary;};
template<int N> struct Snap{int q,h;bitset<N>ones;};
template<int N> struct Trace{int kind,slot,t;vector<Snap<N>>hist;}; // 0 unknown, 1 halt, 2 long

template<int N> Trace<N> trace(const Table&p,int cap){
    assert(cap+1<N/2); int q=0,h=0;bitset<N>ones;vector<Snap<N>>hist;hist.reserve(cap+1);
    for(int t=0;t<=cap;t++){
        hist.push_back({q,h,ones}); int z=h+N/2;assert(0<=z&&z<N);
        int s=2*q+int(ones[z]),a=p[s];
        if(a<=1)return{a==0?0:1,s,t,move(hist)};
        int v=a-2;ones.set(z,v>=12);q=v%6;h+=v%12>=6?1:-1;
    }
    return{2,-1,cap+1,move(hist)};
}
template<int N> struct Masks{
    array<bitset<N>,N> R,L;
    Masks(){bitset<N> l;for(int i=0;i<N;i++){l.set(i);L[i]=l;
        R[i]=~l;R[i].set(i);}}
};
template<int N> optional<Witness> side(const vector<Snap<N>>&hist,int maxEntry,int maxPeriod){
    static const Masks<N> masks;
    int me=min<int>(hist.size(),maxEntry);
    for(int e=0;e<me;e++){
        int lo=numeric_limits<int>::max(),hi=numeric_limits<int>::min();
        for(int j=e+1;j<min<int>(hist.size(),e+maxPeriod+1);j++){
            lo=min(lo,hist[j-1].h);hi=max(hi,hist[j-1].h);
            const auto&a=hist[e];const auto&b=hist[j];if(a.q!=b.q)continue;int d=b.h-a.h;
            auto sh=d>=0?(b.ones>>d):(b.ones<<(-d));
            if(d>=0&&((a.ones^sh)&masks.R[lo+N/2]).none())return Witness{e,j-e,true,lo};
            if(d<=0&&((a.ones^sh)&masks.L[hi+N/2]).none())return Witness{e,j-e,false,hi};
        }
    }
    return nullopt;
}
optional<int> closed(const Table&p){
    int seen=1,old=0;
    while(seen!=old){old=seen;for(int q=0;q<6;q++)if(seen>>q&1)for(int a=0;a<2;a++){
        int v=p[2*q+a];if(v<=1)return nullopt;seen|=1<<((v-2)%6);
    }}return seen;
}
struct Node{int kind;Table p;int slot=-1,t=-1,closedMask=0;Witness w{};vector<int>children;}; // kind 0 split,1 halt,2 side,3 closed,4 last,5 sparse
vector<Node> nodes;vector<Table> residual;map<int,map<int,long long>> counts;int maxHalt=0;
long long pow25(int n){long long r=1;while(n--)r*=25;return r;}
map<int,long long> mass;
int push(Node node){int i=nodes.size(),holes=count(node.p.begin(),node.p.end(),0);counts[node.kind][holes]++;if(node.kind!=0)mass[node.kind]+=pow25(holes);nodes.push_back(move(node));return i;}
int sideLeaf(const Table&p,const Witness&w){Node n{2,p};n.w=w;return push(move(n));}
int build(Table&p){
    auto r=trace<256>(p,100);int holes=count(p.begin(),p.end(),0);
    if(r.kind==2){
        if(auto w=side<256>(r.hist,60,30))return sideLeaf(p,*w);
        if(auto m=closed(p)){Node n{3,p};n.closedMask=*m;return push(move(n));}
        auto x=trace<2048>(p,1000);
        if(x.kind==2){
            if(auto w=side<2048>(x.hist,500,200))return sideLeaf(p,*w);
            Node n{5,p};n.t=residual.size();residual.push_back(p);return push(move(n));
        }
        r.kind=x.kind;r.slot=x.slot;r.t=x.t;
    }
    if(r.kind==1){maxHalt=max(maxHalt,r.t+1);Node n{1,p};n.t=r.t;return push(move(n));}
    assert(r.kind==0&&p[r.slot]==0);
    if(holes==1&&all_of(p.begin(),p.end(),[](int a){return a!=1;})){
        maxHalt=max(maxHalt,r.t+1);Node n{4,p};n.slot=r.slot;n.t=r.t;return push(move(n));
    }
    assert(holes>1);Node n{0,p};n.slot=r.slot;n.children.reserve(25);
    auto child=[&](int v){p[r.slot]=v;n.children.push_back(build(p));};
    child(1);for(int q=0;q<6;q++)for(int a:{2,8,14,20})child(a+q);
    p[r.slot]=0;return push(move(n));
}
void printTable(ostream&out,const Table&p){out<<'[';for(int i=0;i<12;i++){if(i)out<<',';out<<p[i];}out<<']';}
int main(int argc,char**argv){
    if(argc!=4){cerr<<"usage: sparse_census D1code F0code output-prefix\n";return 2;}
    int d=atoi(argv[1]),f=atoi(argv[2]);assert(1<=d&&d<=25&&1<=f&&f<=25);Table p={21,0,22,0,11,0,16,d,0,0,f,0};
    int root=build(p);assert(root==(int)nodes.size()-1);
    ofstream residualOut(string(argv[3])+".hard.txt");for(int i=0;i<(int)residual.size();i++){residualOut<<i;for(int a:residual[i])residualOut<<' '<<(a?a:1);residualOut<<'\n';}
    ofstream out(string(argv[3])+".nodes.jsonl");for(const auto&n:nodes){out<<"{\"kind\":"<<n.kind<<",\"p\":";printTable(out,n.p);if(n.kind==0){out<<",\"slot\":"<<n.slot<<",\"children\":[";for(int i=0;i<25;i++){if(i)out<<',';out<<n.children[i];}out<<']';}if(n.kind==1||n.kind==4||n.kind==5)out<<",\"t\":"<<n.t;if(n.kind==4)out<<",\"slot\":"<<n.slot;if(n.kind==2)out<<",\"w\":["<<n.w.entry<<','<<n.w.period<<','<<(n.w.right?"true":"false")<<','<<n.w.boundary<<']';if(n.kind==3)out<<",\"mask\":"<<n.closedMask;out<<"}\n";}
    long long sum=0;for(auto[k,v]:mass)sum+=v;assert(sum==pow25(6));
    cerr<<"root="<<root<<" nodes="<<nodes.size()<<" hard="<<residual.size()<<" maxHalt="<<maxHalt<<"\n";
    for(auto&[k,c]:counts){cerr<<"kind "<<k<<" mass "<<mass[k]<<":";for(auto[h,n]:c)cerr<<" "<<h<<"h="<<n;cerr<<'\n';}
}
