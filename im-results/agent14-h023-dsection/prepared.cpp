// Literal primitive simulator for the second first-contact counter cylinder.
// g++ -O3 -std=c++17 prepared.cpp -o prepared && ./prepared
#include <cstdint>
#include <iostream>
#include <vector>
struct T{int q,w,dx;};
// Reflected orientation, no macro/edge-run implementation.
constexpr T tab[6][2]={
{{1,1,-1},{4,1,-1}},
{{2,0,-1},{-1,0,0}},
{{3,1,-1},{3,0,-1}},
{{4,1,1},{5,0,1}},
{{0,1,-1},{3,0,1}},
{{2,1,1},{1,1,-1}}
};
int main(){
 constexpr int limit=18000000,zero=limit+10000;
 std::vector<uint8_t> tape(2*zero+1);
 constexpr int J=3158;
 int x=zero,q=3;
 for(int i=0;i<=J;i++)tape[zero-2*i-1]=1;
 tape[zero+1]=1;
 for(int i=3;i<=7;i++)tape[zero+i]=1;
 for(int t=1;t<=limit;t++){
  auto tr=tab[q][tape[x]];
  if(tr.q<0){
   std::cout<<"C("<<J<<") failed query "<<t<<" state "<<char('A'+q)<<" bit "<<int(tape[x])<<"\n";
   return t==17808348?0:1;
  }
  tape[x]=tr.w;x+=tr.dx;q=tr.q;
 }
 std::cout<<"no halt\n";return 2;
}
