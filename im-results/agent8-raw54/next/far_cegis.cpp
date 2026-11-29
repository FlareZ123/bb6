// Incremental SAT-guided search for one-sided FAR certificates.
// Discovery only: positive DFA witnesses require independent FAR kernel replay.
// Link against CaDiCaL's IPASIR implementation. Uses only the public IPASIR API.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
extern "C" { void* ipasir_init(); void ipasir_release(void*); void ipasir_add(void*,int); int ipasir_solve(void*); int ipasir_val(void*,int); void ipasir_set_terminate(void*,void*,int(*)(void*)); }
using U=unsigned __int128;
using Table=array<int,12>;
using Dfa=vector<int>;
using Clock=chrono::steady_clock;
constexpr int MAXD=21, MAXN=6*MAXD+1;
struct Rule {int dst,src,off,edge;};
struct Answer {bool valid;uint64_t conflict;};
static int bit(U x) {uint64_t lo=uint64_t(x);return lo?__builtin_ctzll(lo):64+__builtin_ctzll(uint64_t(x>>64));}
static int digit(char x){return x>='a'?x-'a'+10:x-'0';}
static char chr(int x){return x<10?'0'+x:'a'+x-10;}
static Table parse(string s){s.erase(remove(s.begin(),s.end(),'_'),s.end());assert(s.size()==36);Table p;for(int i=0;i<12;i++){char w=s[3*i],r=s[3*i+1],q=s[3*i+2];assert(w=='-'||((w=='0'||w=='1')&&(r=='L'||r=='R')&&q>='A'&&q<='F'));p[i]=w=='-'?-1:12*(w-'0')+6*(r=='R')+q-'A';}return p;}

// When an NFA edge is added, retain a sufficient subset of DFA assignments
// for its derivation. A zero-edge path to halt yields a learned blocking clause.
// All proof obligations below are finite monotone inference rules.
static Answer check(const Table& p,const Dfa& dfa,bool rev){
    int d=int(dfa.size()/2),n=6*d+1,h=n-1;
    assert(d>0&&d<=MAXD&&int(dfa.size())==2*d&&dfa[0]==0);
    U rows[2*MAXN]{};
    // Uninitialized entries are never read unless the corresponding bit exists.
    uint64_t reason[2*MAXN][MAXN];
    Rule rules[24*MAXD];int nr=0;
    auto insert=[&](int i,int j,uint64_t why){U x=U(1)<<j;if(rows[i]&x)return false;rows[i]|=x;reason[i][j]=why;return true;};
    insert(h,h,0);insert(n+h,h,0);
    for(int l=0;l<d;l++)for(int q=0;q<6;q++)for(int a=0;a<2;a++){
        int v=p[2*q+a],i=a*n+6*l+q;
        if(v<0){insert(i,h,0);continue;}
        int w=v/12,to=v%6;
        if((v%12>=6)!=rev){int k=2*l+w;insert(i,6*dfa[k]+to,uint64_t(1)<<k);}
        else for(int j=0;j<d;j++)for(int b=0;b<2;b++)if(dfa[2*j+b]==l){assert(nr<24*MAXD);rules[nr++]={i,b*n+6*j+to,w*n,2*j+b};}
    }
    for(;;){
        uint64_t reachReason[MAXN];reachReason[0]=0;
        U pending=1,seen=1;
        while(pending){int i=bit(pending);pending&=pending-1;if(i==h)return {false,reachReason[i]&~uint64_t(1)};U fresh=rows[i]&~seen;seen|=fresh;pending|=fresh;
            while(fresh){int j=bit(fresh);fresh&=fresh-1;reachReason[j]=reachReason[i]|reason[i][j];}}
        bool change=false;
        for(int x=0;x<nr;x++){
            auto [dst,src,off,edge]=rules[x];U via=rows[src];
            while(via){int k=bit(via);via&=via-1;U fresh=rows[off+k]&~rows[dst];
                while(fresh){int j=bit(fresh);fresh&=fresh-1;change|=insert(dst,j,(uint64_t(1)<<edge)|reason[src][k]|reason[off+k][j]);}}
        }
        if(!change)return {true,0};
    }
}

struct Budget {Clock::time_point until;};
static int expired(void* p){return Clock::now()>=static_cast<Budget*>(p)->until;}
struct SearchResult{Dfa dfa;int iterations;bool exhausted;};
static SearchResult search(const Table& p,int d,bool rev,int limit,double seconds){
    void* sat=ipasir_init();
    Budget budget{Clock::now()+chrono::duration_cast<Clock::duration>(chrono::duration<double>(seconds))};
    ipasir_set_terminate(sat,&budget,expired);
    auto var=[&](int i,int j){return i*d+j+1;};
    auto clause=[&](const vector<int>& lits){for(int x:lits)ipasir_add(sat,x);ipasir_add(sat,0);};
    for(int i=0;i<2*d;i++){
        vector<int> c;for(int j=0;j<d;j++)c.push_back(var(i,j));clause(c);
        for(int j=0;j<d;j++)for(int k=j+1;k<d;k++)clause({-var(i,j),-var(i,k)});
        // Every reachable DFA admits a numbering with ordered first appearances.
        // Unreachable states need not be considered; smaller dimensions are tested first.
        for(int j=2;j<d;j++){c={-var(i,j)};for(int k=0;k<i;k++)c.push_back(var(k,j-1));clause(c);}
    }
    clause({var(0,0)});
    // To search exactly d reachable states, a state must be introduced by an
    // earlier source row. This canonical BFS restriction is symmetry-only.
    for(int j=1;j<d;j++){vector<int> c;for(int i=0;i<2*j;i++)c.push_back(var(i,j));clause(c);}
    int it=0;bool exhausted=false;Dfa found;
    for(;it<limit && Clock::now()<budget.until;){
        int status=ipasir_solve(sat);if(status!=10){exhausted=status==20;break;}
        it++;Dfa a(2*d,-1);for(int i=0;i<2*d;i++)for(int j=0;j<d;j++)if(ipasir_val(sat,var(i,j))>0){assert(a[i]==-1);a[i]=j;}
        for(int v:a)assert(v>=0);auto r=check(p,a,rev);
        if(r.valid){found=move(a);break;}
        vector<int> c;for(int i=1;i<2*d;i++)if(r.conflict>>i&1)c.push_back(-var(i,a[i]));clause(c);
    }
    ipasir_release(sat);return {move(found),it,exhausted};
}

int main(int argc,char**argv){
    if(argc!=6){cerr<<"usage: far_cegis INPUT BANK OUTPUT MAX_DIM SECONDS_PER_DIM_ORIENTATION\n";return 2;}
    int maxd=stoi(argv[4]);double seconds=stod(argv[5]);assert(maxd>=1&&maxd<=MAXD&&seconds>0);
    vector<pair<bool,Dfa>> bank;{ifstream in(argv[2]);string s;while(in>>s){Dfa a;for(int j=1;j<(int)s.size();j++)a.push_back(digit(s[j]));int d=int(a.size()/2);assert(d>0&&d<=MAXD&&a.size()==size_t(2*d)&&a[0]==0);for(int x:a)assert(x>=0&&x<d);bank.emplace_back(s[0]=='1',move(a));}}
    ifstream in(argv[1]);ofstream out(argv[3]);string s;int n=0,yes=0,reuse=0;long long attempts=0;auto start=Clock::now();
    while(in>>s){Table p=parse(s);Dfa found;bool rev=false;int it=0,dim=0;string source;
        for(const auto& [r,a]:bank)if(check(p,a,r).valid){found=a;rev=r;source="reuse";reuse++;break;}
        for(int d=1;d<=maxd&&found.empty();d++)for(int r=0;r<2&&found.empty();r++){
            auto z=search(p,d,bool(r),200000,seconds);it+=z.iterations;if(!z.dfa.empty()){found=move(z.dfa);rev=bool(r);source="cegis";bank.emplace_back(rev,found);}}
        if(!found.empty()){yes++;dim=int(found.size()/2);out<<s<<'\t'<<rev<<'\t'<<dim<<'\t';for(int x:found)out<<chr(x);out<<'\t'<<source<<'\t'<<it<<'\n';out.flush();}
        n++;attempts+=it;if(n%10==0)cerr<<"n="<<n<<" found="<<yes<<" reuse="<<reuse<<" models="<<attempts<<" sec="<<chrono::duration<double>(Clock::now()-start).count()<<'\n';
    }
    cerr<<"TOTAL n="<<n<<" found="<<yes<<" reuse="<<reuse<<" models="<<attempts<<" sec="<<chrono::duration<double>(Clock::now()-start).count()<<'\n';
}
