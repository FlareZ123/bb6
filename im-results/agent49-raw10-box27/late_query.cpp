// First-query accelerator; no survival-based nonhalting inference.
#include <array>
#include <vector>
#include <iostream>
#include <sstream>
#include <string>
#include <algorithm>
using namespace std;
using Row=array<int,12>;
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):1000000;
 if(N<0||N>1000000000)return 2;
 vector<unsigned char> tape(2*size_t(N)+3);
 string line;long long n=0,solved=0;
 while(getline(cin,line)){
   if(line.empty()||line[0]=='#')continue;
   replace(line.begin(),line.end(),',',' ');
   istringstream in(line);Row r;
   for(int &x:r)if(!(in>>x)||x< -1||x>24)return 2;
   fill(tape.begin(),tape.end(),0);
   int q=0,h=N+1,t=0,i=0;
   for(;t<=N;t++){
      i=2*q+tape[h];int v=r[i];
      if(v<=0)break;
      int z=v-1;tape[h]=(z>>1)&1;q=z>>2;h+=(z&1)?1:-1;
   }
   if(t<=N){
     for(int j=0;j<12;j++)cout<<(j?",":"")<<r[j];
     cout<<'\t'<<i<<'\t'<<t<<'\n'<<flush;
     solved++;
   }else{for(int j=0;j<12;j++)cerr<<(j?",":"")<<r[j];cerr<<'\n';}
   n++;
 }
 cerr<<"# total "<<n<<" resolved "<<solved<<" unresolved "<<n-solved<<'\n';
}
