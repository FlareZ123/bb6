#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>

int main(){
 const std::string table="1RB0RC0LA0LC1LD0RB1LE---1RF0LB1RA0RF";
 std::vector<unsigned char> tape(1000000);int h=500000,q=0,lo=h,hi=h;
 for(long long j=0;j<251499091LL;++j){int k=6*q+3*tape[h];assert(table[k]!='-');tape[h]=table[k]-'0';q=table[k+2]-'A';h+=table[k+1]=='R'?1:-1;lo=std::min(lo,h);hi=std::max(hi,h);assert(h>=4&&h<(int)tape.size());}
 std::cout<<"state "<<char('A'+q)<<" head "<<h-500000<<" lo "<<lo-500000<<" hi "<<hi-500000<<'\n';
 assert(q==1&&h-500000==637&&lo-500000==-43&&tape[h]==0);
 std::string s;for(int j=h;j>=lo;j-=4){int b=0;for(int o=0;o<4;++o)b=2*b+tape[j-o];s+="0123456789ABCDEF"[b];}
 for(int j=h+1;j<(int)tape.size();++j)assert(tape[j]==0);
 const std::string expected=std::string(10,'6')+"199986596661866196199986596659658618618661966618665861866196186598618619965866586599965861861861866186586661961986599665865866596186199665961866596186659661830C8";
 std::cout<<s<<'\n';assert(s==expected);std::cout<<"authenticated saved frontier by direct blank replay\n";
}
