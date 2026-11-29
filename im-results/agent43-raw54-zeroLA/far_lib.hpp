// Untrusted discovery. FAR fixedpoint from Agent8's oneRD_mutant_bank.cpp.
// Outputs all exact masks for replay with FAR.Data.fastValid.
#define main scan_main
#include "scan.cpp"
#undef main
using U=unsigned __int128;
struct Rule{int dst,src,off;};
U compose(U mask,const U* rows){U v=0;while(mask){uint64_t lo=mask;int j=lo?__builtin_ctzll(lo):64+__builtin_ctzll((uint64_t)(mask>>64));v|=rows[j];mask&=mask-1;}return v;}
string dec(U x){if(!x)return "0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
bool far(T const&m,vector<int>const&dfa,bool rev,ostream*o=nullptr){int d=dfa.size()/2,N=6*d+1,H=N-1;assert(d<=20&&dfa[0]==0);U tr[254]{};Rule rules[10000];int nr=0;U halt=U(1)<<H;tr[H]=tr[N+H]=halt;for(int l=0;l<d;l++)for(int q=0;q<6;q++)for(int a=0;a<2;a++){int v=m[2*q+a],x=v<0?-1:4*(v%6)+2*(v/12)+(v%12>=6),i=a*N+6*l+q;if(x<0)tr[i]=halt;else {int w=(x>>1)&1,n=x/4;if(bool(x&1)!=rev)tr[i]=U(1)<<(6*dfa[2*l+w]+n);else for(int j=0;j<d;j++)for(int b=0;b<2;b++)if(dfa[2*j+b]==l)rules[nr++]={i,b*N+6*j+n,w*N};}}for(int k=0;k<500;k++){U cur=1,seen=0;while(cur){seen|=cur;if(seen&halt)return false;cur=compose(cur,tr)&~seen;}bool changed=false;for(int i=0;i<nr;i++){auto r=rules[i];U x=tr[r.dst]|compose(tr[r.src],tr+r.off);if(x!=tr[r.dst]){tr[r.dst]=x;changed=true;}}if(!changed){if(o){*o<<rev<<' '<<d;for(auto x:dfa)*o<<' '<<x;for(int i=0;i<2*N;i++)*o<<' '<<dec(tr[i]);U z=halt;while(true){U v=z;for(int i=0;i<N;i++)if(tr[i]&z)v|=U(1)<<i;if(v==z)break;z=v;}*o<<' '<<dec(z);}return true;}}return false;}
T parse(string s){T p;for(int i=0;i<12;i++)p[i]=s[3*i]=='-'?-1:12*(s[3*i]-'0')+6*(s[3*i+1]=='R')+s[3*i+2]-'A';return p;}
