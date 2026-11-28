// Raw30 normalized first-hole cut using the existing exact linear side scanner.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include "side_scan.hpp"
using namespace std;
using Table=array<int,12>;using Res=side_scan::Result;
side_scan::Scanner scanner;
int limit=500;
int encode(char w,char r,char q){return (w-'0')*12+(r=='R')*6+(q-'A');}
string decode(int a){return a<0?"---":string(1,'0'+a/12)+char(a%12>=6?'R':'L')+char('A'+a%6);}
Table parse(string s){Table p;for(int i=0;i<12;i++)p[i]=s[3*i]=='-'?-1:encode(s[3*i],s[3*i+1],s[3*i+2]);return p;}
string show(Table const&p){string s;for(auto a:p)s+=decode(a);return s;}
int mask(Table const&p){int seen=1,todo=1;while(todo){int q=__builtin_ctz(todo);todo&=todo-1;for(int a=0;a<2;a++){int x=p[q*2+a];if(x<0)return 0;int d=1<<(x%6);todo|=d&~seen;seen|=d;}}return seen;}
array<uint64_t,5> cnt{};array<uint64_t,5> mass{};uint64_t pow25(int n){uint64_t p=1;while(n--)p*=25;return p;}
int maxDelay(const Table& p,int state=0,int seen=1){int out=0;for(int q=0;q<6;q++)if(!(seen>>q&1)){int a=p[2*q];if(a==-1||(a>=0&&a/12==0&&a%6==state))out=max(out,1+maxDelay(p,q,seen|(1<<q)));}return out;}
int maxscore=0;string maxcode;ofstream out,op;
void emit(Table const&p,int cut,Res a,int holes,uint64_t mult){cnt[a.typ]++;if(a.typ!=4)mass[a.typ]+=mult*pow25(holes);else mass[4]+=mult*pow25(holes-1);out<<show(p)<<' '<<cut<<' '<<a.typ<<' '<<a.n<<' '<<a.s<<' '<<a.e<<' '<<a.k<<' '<<a.dir<<' '<<a.b<<'\n';if(a.typ==0)op<<show(p)<<'\n';}
void build(Table p,int cut,int holes,int depth,uint64_t mult){
 if(int m=mask(p)){emit(p,cut,{3,m,0,0,0,0,0},holes,mult);return;}
 auto a=scanner.run(p,limit);
 if(a.typ==2){emit(p,cut,a,holes,mult);return;}
 if(a.typ==0||depth==0){emit(p,cut,{0,0,0,0,0,0,0},holes,mult);return;}
 auto h=p;h[a.s]=-2;int score=a.n+1+maxDelay(h);if(score>maxscore){maxscore=score;maxcode=show(p);}
 if(holes==1){emit(p,cut,a,holes,mult);return;}
 a.typ=4;emit(p,cut,a,holes,mult);
 for(int q=0;q<=min(cut,5);q++)for(int w=0;w<2;w++)for(int r=0;r<2;r++){
  p[a.s]=12*w+6*r+q;build(p,max(cut,q+1),holes-1,depth-1,mult*(q==cut?6-cut:1));
 }
}
int main(int argc,char**argv){if(argc!=5)return 2;int act=stoi(argv[1]);limit=stoi(argv[2]);int depth=stoi(argv[3]);string prefix=argv[4];auto p=parse("1RB---1RC---0RD---1LB---------------");int cut=4,holes=8;uint64_t mult=1;if(act>=0){if(act>=24||act%6>cut)return 2;p[5]=act;mult=act%6==cut?2:1;cut=max(cut,act%6+1);holes--;}
 out.open(prefix+".tsv");op.open(prefix+".open");build(p,cut,holes,depth,mult);for(auto x:cnt)cout<<x<<' ';cout<<"\nmass ";for(auto x:mass)cout<<x<<' ';cout<<"\nmaxscore "<<maxscore<<' '<<maxcode<<'\n';}
