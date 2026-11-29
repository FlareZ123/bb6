// Independent bounded simulation of the last D104 candidate. Not a nonhalt proof.
#include <iostream>
#include <vector>
#include <string>
#include <cstdint>
#include <algorithm>
int main() {
    const std::string p="1RB1LD1RC0RB0RD1RF0LD0LE1RA1LE---0LD";
    std::vector<unsigned char> t(2000000);
    int x=1000000,q=0,lo=x,hi=x;
    for(uint64_t i=0;i<1000000000ULL;i++) {
        const int j=3*(q*2+t[x]);
        if(p[j]=='-') { std::cout<<"HALT "<<i<<"\n"; return 0; }
        t[x]=p[j]-'0';
        x+=(p[j+1]=='R'?1:-1);
        q=p[j+2]-'A';
        lo=std::min(lo,x); hi=std::max(hi,x);
        if(x<0||x>=int(t.size())) return 2;
        if((i+1)%100000000==0) std::cout<<i+1<<" width "<<hi-lo<<"\n";
    }
}
// Local run: 1,000,000,000 moves without halt, visited interval span 21506.
// Sampled spans per 100M: 6813,9629,11789,13608,15211,16664,17996,19238,20403,21506.
// Square-root-like growth motivates sweep recurrence analysis, but does not prove it.
