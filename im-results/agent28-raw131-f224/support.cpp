#include <bits/stdc++.h>
using namespace std;
extern "C" {void* ipasir_init();void ipasir_release(void*);void ipasir_add(void*,int);int ipasir_solve(void*);int ipasir_val(void*,int);void ipasir_set_terminate(void*,void*,int(*)(void*));}
using U=uint64_t;
struct E {int x,y; U mask;};
int main(int argc,char**argv){int k=stoi(argv[1]);double sec=stod(argv[2]);assert(k<=32);void*s=ipasir_init();auto var=[&](int i,int b,int j){return 1+(2*i+b)*k+j;};auto clause=[&](vector<int>const&a){for(int x:a)ipasir_add(s,x);ipasir_add(s,0);};for(int i=0;i<k;i++)for(int b=0;b<2;b++){vector<int>a;for(int j=0;j<k;j++)a.push_back(var(i,b,j));clause(a);for(int j=0;j<k;j++)for(int l=0;l<j;l++)clause({-a[j],-a[l]});}
// Canonical accessibility ordering.
for(int j=1;j<k;j++){vector<int>a;for(int e=0;e<2*j;e++)a.push_back(var(e/2,e%2,j));clause(a);if(j>1)for(int e=0;e<2*j;e++){vector<int>b={-var(e/2,e%2,j)};for(int p=0;p<e;p++)b.push_back(var(p/2,p%2,j-1));clause(b);}}
auto end=chrono::steady_clock::now()+chrono::milliseconds((long long)(sec*1000));ipasir_set_terminate(s,&end,[](void*p){return int(chrono::steady_clock::now()>=*static_cast<chrono::steady_clock::time_point*>(p));});
long long iter=0,tot=0;int T[32][2];
while(true){int ans=ipasir_solve(s);if(ans!=10){cout<<"result "<<ans<<" iter "<<iter<<"\n";break;}++iter;for(int i=0;i<k;i++)for(int b=0;b<2;b++)for(int j=0;j<k;j++)if(ipasir_val(s,var(i,b,j))>0)T[i][b]=j;
auto push=[&](int x,string_view w,U&mask){for(auto it=w.rbegin();it!=w.rend();++it){int b=*it-'0';mask|=U(1)<<(2*x+b);x=T[x][b];}return x;};
// Each relation edge and each bad state carries a sufficient set of transition assignments.
// Accessibility ordering guarantees all states reachable in every model.
vector<U> P(2*k*k),bad(k),acc(k);vector<char> hasP(2*k*k),hasB(k),hasA(k);deque<int> q;
auto offer=[&](int g,int x,int y,U m){int id=(g*k+x)*k+y;if(!hasP[id]||__builtin_popcountll(m)<__builtin_popcountll(P[id])){hasP[id]=1;P[id]=m;q.push_back(id);}};
auto base=[&](int g,string_view a,string_view b,int t){U m=0;int x=push(t,a,m),y=push(t,b,m);offer(g,x,y,m);};
for(int t=0;t<k;t++){base(0,"011","1110",t);base(1,"001","0101",t);base(1,"0000","01110",t);}for(int z=0;z<4;z++)base(1,string(z,'0'),"01110",0);base(0,"01","11101110",0);
while(!q.empty()){int id=q.front();q.pop_front();int g=id/(k*k),x=id/k%k,y=id%k;U m=P[id],n=m;int a=push(x,"1",m),b=push(y,g?"1":"0",m);offer(1-g,a,b,m);a=push(x,"010",n);b=push(y,"111",n);offer(0,a,b,n);}
auto ob=[&](int x,U m){if(!hasB[x]||__builtin_popcountll(m)<__builtin_popcountll(bad[x])){hasB[x]=1;bad[x]=m;q.push_back(x);}};for(int t=0;t<k;t++){U m=0;int x=push(t,"0001",m);ob(x,m);}while(!q.empty()){int t=q.front();q.pop_front();for(string_view w:{"1","010"}){U m=bad[t];int x=push(t,w,m);ob(x,m);}}
auto oa=[&](int x,U m){if(!hasA[x]||__builtin_popcountll(m)<__builtin_popcountll(acc[x])){hasA[x]=1;acc[x]=m;q.push_back(x);}};U m=0;int x=push(0,"1110",m);oa(x,m);while(!q.empty()){int x=q.front();q.pop_front();for(int g=0;g<2;g++)for(int y=0;y<k;y++){int id=(g*k+x)*k+y;if(hasP[id])oa(y,acc[x]|P[id]);}}
U conflict=0;bool fail=false;for(int i=0;i<k;i++)if(hasA[i]&&hasB[i]){U m=acc[i]|bad[i];if(!fail||__builtin_popcountll(m)<__builtin_popcountll(conflict))conflict=m;fail=true;}
if(!fail){cout<<"result 10 iter "<<iter<<"\n";for(int i=0;i<k;i++)cout<<T[i][0]<<" "<<T[i][1]<<" "<<int(hasA[i])<<"\n";break;}vector<int>a;for(int i=0;i<k;i++)for(int b=0;b<2;b++)if((conflict>>(2*i+b))&1)a.push_back(-var(i,b,T[i][b]));clause(a);tot+=a.size();if(iter%10000==0)cerr<<k<<" iter "<<iter<<" avg "<<double(tot)/iter<<"\n";}
ipasir_release(s);}
