#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <fstream>
using namespace std;using U=uint64_t;using Table=array<int,12>;using Dfa=vector<int>;
struct Rule{int dst,src,off;};
U zeroClosure(const vector<U>& rows,int n){U z=U(1)<<(n-1);while(true){U old=z;for(int i=0;i<n;i++)if(rows[i]&z)z|=U(1)<<i;if(z==old)return z;}}
bool synth(const Table& p,const Dfa& dfa,bool reflect){int d=dfa.size()/2,n=6*d+1,H=n-1;U halt=U(1)<<H;vector<U> rows(2*n);vector<Rule> rules;rules.reserve(6*d*4);rows[H]=rows[n+H]=halt;for(int l=0;l<d;l++)for(int q=0;q<6;q++)for(int a=0;a<2;a++){int dst=a*n+6*l+q,v=p[2*q+a];if(v<0){rows[dst]=halt;continue;}int w=v/12,r=(v/6)%2,next=v%6;if(reflect)r^=1;if(r)rows[dst]=U(1)<<(6*dfa[2*l+w]+next);else for(int j=0;j<d;j++)for(int b=0;b<2;b++)if(dfa[2*j+b]==l)rules.push_back({dst,b*n+6*j+next,w*n});}for(;;){U z=zeroClosure(rows,n);if(z&1)return false;bool change=false;for(auto [dst,src,off]:rules){U x=rows[dst],s=rows[src];while(s){int j=__builtin_ctzll(s);s&=s-1;x|=rows[off+j];}if(x!=rows[dst]){rows[dst]=x;change=true;}}if(!change)return true;}}
Table parse(string s){s.erase(remove(s.begin(),s.end(),'_'),s.end());Table p;for(int i=0;i<12;i++)p[i]=s[3*i]=='-'?-1:(s[3*i]-'0')*12+(s[3*i+1]=='R')*6+s[3*i+2]-'A';return p;}
int main(int argc,char**argv){ifstream in(argv[1]);vector<pair<bool,Dfa>> bank;string a;while(in>>a){if(a=="-")continue;Dfa d;for(int i=1;i<(int)a.size();i++)d.push_back(a[i]-'0');bank.emplace_back(a[0]=='1',d);}string t;int id;while(cin>>id>>t){auto p=parse(t);bool found=false;for(const auto&[r,d]:bank)if(synth(p,d,r)){cout<<id<<' '<<r;for(int k:d)cout<<k;cout<<'\n';found=true;break;}if(!found)cout<<id<<" -\n";}}
