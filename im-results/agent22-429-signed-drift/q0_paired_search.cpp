// Exact finite carry-strip search; no exponential-rank integers required.
// Build: g++ -O3 -std=c++20 q0_paired_search.cpp -o q0_paired_search
// Examples: ./q0_paired_search 23 117 117 --all
//           ./q0_paired_search 23 117 117 --plus --all
// --plus requires one additional macro step; --all continues after witnesses.
// Computational evidence, not a kernel-checked finite exclusion certificate.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
#include <chrono>
constexpr std::array<int,4> D{0,1,4,5}, C{3,5,4,6}, O{0,6,18,32};
struct Edge{int r,d,Q,F;};
struct State{int i,q,e,Q,f; bool operator==(const State&)const=default;};
struct Hash{size_t operator()(const State&s)const {size_t h=s.i;for(auto n:{s.q,s.e,s.Q,s.f})h=h*0x9e3779b97f4a7c15ULL+n;return h;}};
struct Search {
    int a,b,k,e0,q1,e1;
    std::vector<int>w,v,z;
    uint64_t nodes=0,seams=0,bad=0,memo=0;
    std::unordered_set<State,Hash> dead;
    bool found=false, plus=false, all=false;
    Search(int a,int k,bool plus,bool all):a(a),k(k),w(k),v(k),z(k),plus(plus),all(all){}
    static std::vector<Edge> edges(int a,int q,int e){
        std::vector<Edge> out;out.reserve(4);
        for(int d=0;d<4;++d)for(int r=0;r<4;++r){
            int n=e+a*D[r]+D[d]*q+O[d];
            if(n%16==0)out.push_back({r,d,q+C[d],n/16});
        }
        return out;
    }
    static int floor16(int x){return x>=0?x/16:-((-x+15)/16);}
    bool cone(){
        int L=0;for(int r:w)L+=C[r];
        int R=L,c1=0,c2=b-L; bool nz=false;
        for(int r:w){
            int x=(b-R)*D[r]+O[r];
            c1=floor16(c1+x);
            int s=c2+3*x;c2=floor16(s);nz|=(s!=16*c2);
            R-=C[r];
        }
        return c1<e0 && (3*e0-a<c2 || (3*e0-a==c2 && nz));
    }
    int emit(int Q,int f){
        ++seams; if(!cone()){++bad;return 1;}
        bool next=false; for(int t=0;t<4;++t)next|=(f+a*D[z[0]]+D[t]*Q+O[t])%16==0;
        if(plus&&!next){++bad;return 1;}
        std::cout<<"CROSSING a="<<a<<" b="<<b<<" k="<<k<<" e="<<e0<<" next="<<next<<"\nw=";for(int r:w)std::cout<<D[r];std::cout<<"\nv=";for(int d:v)std::cout<<D[d];std::cout<<"\nz=";for(int d:z)std::cout<<D[d];std::cout<<"\n"<<std::flush;
        found=true;return 2;
    }
    // 0 = no seam completion regardless of prior history; 1 = rejected
    // seam completion(s); 2 = accepted witness. Only 0 is memoized:
    // cone validity and the extra step depend on prefix history.
    int dfs(int i,int q,int e,int Q,int f){
        ++nodes;
        if(q+3*(k-i)>q1||q+6*(k-i)<q1)return 0;
        if(i==k){if(q!=q1||e!=e1)return 0;return emit(Q,f);}
        State key{i,q,e,Q,f};if(dead.contains(key)){++memo;return 0;}
        int result=0;
        for(const Edge&x:edges(a,q,e)){
            for(int t=0;t<4;++t){int n=f+a*D[x.d]+D[t]*Q+O[t];if(n%16!=0)continue;
                w[i]=x.r;v[i]=x.d;z[i]=t;
                int r=dfs(i+1,x.Q,x.F,Q+C[t],n/16);
                if(r==2&&!all)return 2;
                result=std::max(result,r);
            }
        }
        if(result==0)dead.insert(key);
        return result;
    }
    static std::vector<std::pair<int,int>> nextLayer(int a,const std::vector<std::pair<int,int>>&layer){
        std::vector<std::pair<int,int>> next;
        for(auto[q,e]:layer)for(const Edge&x:edges(a,q,e))next.emplace_back(x.Q,x.F);
        std::sort(next.begin(),next.end());next.erase(std::unique(next.begin(),next.end()),next.end());
        return next;
    }
    bool run(const std::vector<std::pair<int,int>>&ends){for(b=0;b<6;++b)for(e0=0;3*e0<=a+b;++e0)for(auto[q,e]:ends){q1=q;e1=e;dead.clear();if(dfs(0,b,e0,q1,e1)==2&&!all)return true;}return found;}
};
int main(int argc,char**argv){
 if(argc<4){std::cerr<<"usage: q0_paired_search a first_k last_k [--plus] [--all]\n";return 2;}
 int a=std::stoi(argv[1]), k0=std::stoi(argv[2]),k1=std::stoi(argv[3]);
 if(a<1||a>1000000||k0<1||k1<k0||k1>100000){std::cerr<<"unsupported range\n";return 2;}
 bool plus=false,all=false;for(int i=4;i<argc;++i){std::string opt=argv[i];if(opt=="--plus")plus=true;else if(opt=="--all")all=true;else return 2;}
 std::vector<std::pair<int,int>> ends;
 for(int b=0;b<6;++b)for(int e0=0;3*e0<=a+b;++e0)ends.emplace_back(b,e0);
 for(int k=1;k<=k1;++k){
    ends=Search::nextLayer(a,ends);if(k<k0)continue;
    auto t0=std::chrono::steady_clock::now();Search s(a,k,plus,all);bool found=s.run(ends);
    std::cout<<a<<" "<<k<<" nodes="<<s.nodes<<" memo="<<s.memo<<" seams="<<s.seams<<" bad="<<s.bad<<" endpoints="<<ends.size()<<" sec="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()<<"\n"<<std::flush;if(found&&!all)return 0;
 }
}
