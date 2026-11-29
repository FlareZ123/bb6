// Untrusted finite-stack saturation and reproducible recipes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <fstream>
using namespace std; using U=uint64_t;
struct Spec{int kind,n,c,m;U pow,mod;vector<pair<string,string>> rules;int extra=0;Spec(int n):kind(0),n(n),c(0),m(0),pow(0),mod((1ULL<<n)-1){} Spec(int n,int c,int m):kind(1),n(n),c(c),m(m),pow(1),mod(c+m){for(int i=1;i<n;i++)pow*=mod;}
 Spec(int k,const vector<array<string,3>>& groups):kind(2),n(k),c(0),m(0),pow(0),mod(0){for(auto g:groups){string pat=g[0];int c=stoi(g[1]),m=stoi(g[2]);for(int i=0;i<(int)pat.size();i++){string a,b;for(int j=0;j<c+m;j++){a+=pat;if(j<c)b+=pat;}if(find(rules.begin(),rules.end(),make_pair(a,b))==rules.end())rules.emplace_back(a,b);rotate(pat.begin(),pat.begin()+1,pat.end());}}}
 Spec(int k,int cap,int tag,bool):kind(3),n(k),c(cap),m(tag),pow(1ULL<<k),mod((1ULL<<k)-1){}
 Spec(int k,int period,int gram,long):kind(5),n(k),c(period),m(gram),pow((1ULL<<((1<<gram)-1))-1),mod((1ULL<<k)-1){}
 Spec(int k,int period,bool both):kind(6),n(k),c(period),m(both),pow((1ULL<<(period*period))-1),mod((1ULL<<k)-1){}
 Spec(int k,int cap,int p,int both,short):kind(7),n(k),c(cap),m(p),pow(1),mod((1ULL<<(p*p))-1),extra(both){for(int i=0;i<n;i++)pow*=c+m;}
 U push(U x,int b)const{if(kind==7){if(x==0&&b==0)return 0;int base=c+m,p=m,old=x&1;U y=x>>1,runs=y%pow,z=y/pow,a=z&mod,d=z>>(p*p);auto rot=[&](U v){return ((v<<p)|(v>>(p*(p-1))))&mod;};a=rot(a);d=rot(d);if(x==0)runs=1;else if(old==b){U j=runs%base;runs=runs-j+(j<base-1?j+1:c);}else{U drop=(runs*base+1)/pow;runs=(runs*base+1)%pow;if(drop){U v=runs;int offset=0;while(v){offset=(offset+v%base)%p;v/=base;}int bit=old^((n-1)&1);if(bit)a|=1ULL<<(offset*p+drop%p);else if(extra)d|=1ULL<<(offset*p+drop%p);}}return (((((d<<(p*p))|a)*pow+runs)<<1)|b);}
 if(kind==6){if(x==0&&b==0)return 0;U g=x&mod,y=x>>n;int p=c;U lead=y%p;U z=y/p;U a=z&pow,d=z>>(p*p);auto rot=[&](U v){return ((v<<p)|(v>>(p*(p-1))))&pow;};a=rot(a);d=rot(d);int old=g&1;if(old!=b){if(old)a|=1ULL<<(p+lead);else if(m&&x!=0)d|=1ULL<<(p+lead);lead=1%p;}else lead=(lead+1)%p;return (((((d<<(p*p))|a)*p+lead)<<n)|(((g<<1)|b)&mod));}if(kind==5){U g=x&mod,y=x>>n;int width=(1<<m)-1;U all=(1ULL<<(width*c))-1;y=((y<<width)|(y>>(width*(c-1))))&all;U raw=(g<<1)|b;int j=(raw>>(n-m+1))&((1<<m)-1);if(j)y|=1ULL<<(((n-m+1)%c)*width+j-1);return (y<<n)|(raw&mod);}if(kind==3){U g=x&mod,y=x>>n;int run=y%(c+1),ones=y/(c+1);run=min(c,run+int((g&1)!=b));if(m==1)ones=min(c,ones+b);else if(m==2)ones=(ones+b)%(c+1);else if(m==3)ones=(ones+1)%(c+1);return (((U(ones)*(c+1)+run)<<n)|(((g<<1)|b)&mod));}if(kind==2){string w(1,char('0'+b));while(x>1){w+=char('0'+(x&1));x>>=1;}for(;;){bool changed=false;for(auto&[a,z]:rules){auto i=w.find(a);if(i!=string::npos){w.replace(i,a.size(),z);changed=true;break;}}if(!changed)break;}if((int)w.size()>n)w.resize(n);while(!w.empty()&&w.back()=='0')w.pop_back();U y=1;for(auto i=w.rbegin();i!=w.rend();++i)y=y*2+(*i-'0');return y==1?0:y;}if(!kind)return ((x<<1)|b)&mod;int bit=x&1;U runs=x>>1;if(bit!=b)return (((runs*mod+1)%(pow*mod))<<1)|b;int j=runs%mod;if(!j)return x;return ((runs-j+(j<c+m-1?j+1:c))<<1)|b;}
};
struct Stack{Spec sp; vector<U> states{0};unordered_map<U,int> ids{{0,0}};vector<array<int,2>> D{{-1,-1}};vector<vector<pair<int,int>>> E{{{0,0}}};vector<vector<pair<int,int>>> wait{{}};Stack(Spec sp):sp(sp){}int push(int i,int b){int j=D[i][b];if(j>=0)return j;U x=sp.push(states[i],b);auto [it,new_]=ids.emplace(x,states.size());j=it->second;if(new_){states.push_back(x);D.push_back({-1,-1});E.emplace_back();wait.emplace_back();}D[i][b]=j;return j;}};
struct State{int s,l,r;};
struct Learn{array<int,12>tr;Stack sides[2];int cap;bool fail=false;vector<State>todo;unordered_set<U>seen;Learn(const string&t,Spec l,Spec r,int cap):sides{Stack(l),Stack(r)},cap(cap){for(int i=0;i<12;i++){auto p=t.substr(3*i,3);tr[i]=p=="---"?-1:12*(p[0]-'0')+6*(p[1]=='R')+p[2]-'A';}add(0,0,0);}
 void add(int s,int l,int r){U k=(U(s)<<56)|(U(l)<<28)|r;if(!seen.insert(k).second)return;todo.push_back({s,l,r});if(tr[s]<0||int(todo.size())>cap)fail=true;}
 void pop(int i,pair<int,int>e,int pushed){State z=todo[i];int a=tr[z.s];int s=2*(a%6)+e.first;if(a%12>=6)add(s,pushed,e.second);else add(s,e.second,pushed);}
 void edge(int d,int j,int b,int x){auto&st=sides[d];auto p=make_pair(b,x);if(find(st.E[j].begin(),st.E[j].end(),p)!=st.E[j].end())return;st.E[j].push_back(p);for(auto [i,k]:st.wait[j]){pop(i,p,k);if(fail)return;}}
 bool check(){for(int i=0;i<int(todo.size())&&!fail;i++){State z=todo[i];int a=tr[z.s],d=a%12>=6?0:1,w=a/12,x=d?z.r:z.l,p=d?z.l:z.r,j=sides[d].push(x,w);edge(d,j,w,x);if(fail)break;sides[1-d].wait[p].push_back({i,j});for(auto e:sides[1-d].E[p]){pop(i,e,j);if(fail)break;}}return !fail;}
 void dump(ostream&out){out<<todo.size();for(auto& st:sides){out<<' '<<st.states.size();for(int i=0;i<(int)st.states.size();i++){out<<' '<<max(0,st.D[i][0])<<','<<max(0,st.D[i][1])<<':';for(auto [b,p]:st.E[i])out<<b<<','<<p<<';';}}out<<' ';for(auto z:todo)out<<z.s<<','<<z.l<<','<<z.r<<';';out<<'\n';}
};
vector<Spec> specs(){vector<Spec> s;for(int k=1;k<=8;k++)s.emplace_back(k);for(int n=1;n<=4;n++)for(int c=1;c<=5;c++)for(int m=1;m<=4;m++)s.emplace_back(n,c,m);return s;}
vector<string> split(string s,char delim){vector<string> r;size_t i=0;while(i<=s.size()){auto j=s.find(delim,i);if(j==string::npos)j=s.size();r.push_back(s.substr(i,j-i));i=j+1;}return r;}
Spec recipe(string s){auto a=split(s,':');if(s[0]=='G')return Spec(stoi(s.substr(1)));if(s[0]=='C')return Spec(stoi(a[0].substr(1)),stoi(a[1]),stoi(a[2]),true);if(s[0]=='R')return Spec(stoi(a[0].substr(1)),stoi(a[1]),bool(stoi(a[2])));if(s[0]=='S')return Spec(stoi(a[0].substr(1)),stoi(a[1]),stoi(a[2]),stoi(a[3]),short(0));if(s[0]=='W')return Spec(stoi(a[0].substr(1)),stoi(a[1]),stoi(a[2]),0L);int k=stoi(a[0]),c=stoi(a[2]),m=stoi(a[3]);vector<array<string,3>> g;for(auto p:split(a[1],','))if(p.size()*size_t(c+m)<=size_t(k))g.push_back({p,a[2],a[3]});return Spec(k,g);}
int main(int argc,char**argv){
 if(argc!=6&&argc!=7)return 2;ifstream in(argv[1]);ofstream out(argv[2]),unknown(argv[3]);int cap=stoi(argv[4]),preset=stoi(argv[5]);string t;auto ss=specs();vector<pair<Spec,Spec>> pairs;for(auto s:ss)pairs.emplace_back(s,s);
 if(preset>=1)for(int l=1;l<=12;l++)for(int r=1;r<=12;r++)if(l!=r&&l+r<=18)pairs.emplace_back(Spec(l),Spec(r));
 if(preset>=2)for(int n=1;n<=5;n++)for(int c=1;c<=6;c++)for(int m=1;m<=6;m++)pairs.emplace_back(Spec(n,c,m),Spec(n,c,m));
 unordered_map<string,pair<string,string>> recipes;if(argc==7){ifstream f(argv[6]);string l,r;while(f>>t>>l>>r)if(!recipes.emplace(t,make_pair(l,r)).second)return 3;}
 int i=0,good=0;uint64_t stateTotal=0;while(in>>t){bool found=false;
 if(argc==7){auto it=recipes.find(t);if(it==recipes.end())return 4;auto [l,r]=it->second;Learn c(t,recipe(l),recipe(r),cap);if(c.check()){out<<t<<' '<<l<<'/'<<r<<' ';c.dump(out);good++;stateTotal+=c.todo.size();found=true;}}
 else for(auto [l,r]:pairs){Learn c(t,l,r,cap);if(c.check()){out<<t<<' '<<l.kind<<' '<<l.n<<' '<<l.c<<' '<<l.m<<' '<<r.kind<<' '<<r.n<<' '<<r.c<<' '<<r.m<<' ';c.dump(out);good++;stateTotal+=c.todo.size();found=true;break;}}
 if(!found)unknown<<t<<'\n';if(++i%1000==0)cerr<<i<<' '<<good<<' '<<stateTotal<<'\n';}
 cerr<<"total "<<i<<" success "<<good<<" unknown "<<i-good<<" states "<<stateTotal<<'\n';return argc==7&&i!=good?1:0;
}
