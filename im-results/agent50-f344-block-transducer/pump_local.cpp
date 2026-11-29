// Independent guarded replay of the exact local F344 pump.
// Build with g++ -std=c++20 -O3 pump_local.cpp -o pump_local
#include <vector>
#include <string>
#include <iostream>
#include <cassert>
int main(){
 const std::string w="0259986619866586596659965930C330C338619";
 const std::string rules="1RB0RC0LA0LC1LD0RB1LE---1RF0LB1RA0RF";
 const std::string expected="865866659865861966186618618664618672CCB2619C30C30CC30C30C30CE586186186186199658646191961830619618665665986596186186198619C332CCB32CB0C186461861986661966186596186586566658619961961986199659861961961999661961865986198618619918619CB32C98670C30C330C30C30C3396186186186186659619186465860C18658619959966196586186186618670CCB32CCB2C306191861866199865986196586196195999618665865866186659661865";
 int h=5000,q=1;
 std::vector<unsigned char> a(10000);
 for(int i=0;i<(int)w.size();++i){
   int x=std::stoi(w.substr(i,1),nullptr,16);
   for(int j=0;j<4;++j)a[h+3-4*i-j]=(x>>(3-j))&1;
 }
 const int low=h-152,initial=h;
 for(int k=0;k<22213032;++k){
   assert(h>=low&&h<(int)a.size());
   int i=6*q+3*a[h];assert(rules[i]!='-');
   a[h]=rules[i]-'0';h+=rules[i+1]=='L'?-1:1;q=rules[i+2]-'A';
 }
 assert(q==1&&h==initial+1540);
 std::string end;
 for(int p=h+3;p>=low;p-=4){
   int x=0;for(int o=0;o<4;++o)x=2*x+a[p-o];
   end+="0123456789ABCDEF"[x];
 }
 for(int p=h+4;p<(int)a.size();++p)assert(a[p]==0);
 assert(end==w+expected&&end.size()==424);
 std::cout<<"Guarded pump verified: 22213032 steps, shift 1540, exact appended word "<<end.substr(w.size())<<"\n";
}
