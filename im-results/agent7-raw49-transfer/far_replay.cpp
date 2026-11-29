// Replay only: FAR certificates are independently reconstructed and checked in Lean.
#include <cstdint>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
using U=unsigned __int128;
struct Rule {int dst,src,off;};
struct Machine {int id;std::string table;bool solved=false;};
std::vector<Machine> ms;
int D[40],n;
bool check(const std::string &p,int rev){
 const int N=6*n+1,H=N-1; U T[242]={},halt=U(1)<<H;T[H]=T[N+H]=halt;
 Rule rules[5000];int nr=0;
 for(int l=0;l<n;l++)for(int q=0;q<6;q++)for(int a=0;a<2;a++){
  int s=3*(2*q+a),dst=a*N+6*l+q;
  if(p[s]=='-'){T[dst]=halt;continue;}
  int w=p[s]-'0',r=p[s+1]=='R',nxt=p[s+2]-'A';
  if(r!=rev)T[dst]=U(1)<<(6*D[2*l+w]+nxt);
  else for(int j=0;j<n;j++)for(int b=0;b<2;b++)if(D[2*j+b]==l)rules[nr++]={dst,b*N+6*j+nxt,w*N};
 }
 while(true){U z=halt;while(true){U old=z;for(int j=0;j<N;j++)if(T[j]&z)z|=U(1)<<j;if(z&1)return false;if(old==z)break;}
  bool changed=false;for(int i=0;i<nr;i++){auto [dst,src,off]=rules[i];U v=T[dst],bits=T[src];while(bits){v|=T[off+(uint64_t(bits) ? __builtin_ctzll(uint64_t(bits)) : 64+__builtin_ctzll(uint64_t(bits>>64)))];bits&=bits-1;}if(v!=T[dst]){T[dst]=v;changed=true;}}
  if(!changed)return true;
 }
}
void test(int rev){
 for(auto&m:ms)if(!m.solved&&check(m.table,rev)){m.solved=true;std::cout<<m.id<<' '<<rev;for(int i=0;i<2*n;i++)std::cout<<"0123456789abcdefghijklmnopqrstuvwxyz"[D[i]];std::cout<<'\n';}
}
int main(int argc,char**argv){Machine m;while(std::cin>>m.id>>m.table)ms.push_back(m);if(argc>2){std::ifstream f(argv[2]);if(!f)return 1;std::string code;while(f>>code){n=(code.size()-1)/2;if(n>20 || n<1 || code.size()!=2*n+1)continue;bool valid=true;for(int i=0;i<2*n;i++){auto a=std::string("0123456789abcdefghijklmnopqrstuvwxyz").find(code[i+1]);if(a>=size_t(n)){valid=false;break;}D[i]=int(a);}if(valid)test(code[0]-'0');}}for(auto&m:ms)if(!m.solved)std::cerr<<m.id<<' '<<m.table<<'\n';}
