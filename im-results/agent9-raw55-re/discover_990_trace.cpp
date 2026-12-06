// Discovery only. Lean independently checks every generated local rewrite.
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <vector>
#include <map>
#include <tuple>
#include <unordered_map>
#include <queue>
#include <cstdint>
#include <algorithm>
struct P{uint64_t key; int head=-1,cnt=0,stamp=-1;};
int main(){
 std::vector<int>L;std::deque<int>R{0,1,1};int m=-1;
 std::map<std::tuple<int,int,int>,int> lids;
 std::vector<int>s;s.reserve(50000000);uint64_t t=10;
 auto emit=[&](int a,int n,int g,int k){
   auto key=std::make_tuple(a,n,g);auto it=lids.find(key);
   if(it==lids.end()){int id=lids.size();it=lids.emplace(key,id).first;printf("leaf %d %d %d %d\n",id,a,n,g);}
   s.push_back(it->second);t+=k;
 };
 bool bad=false;
 for(int i=0;i<100000000;++i){
   if(m==-1){emit(0,0,0,1);m=0;continue;}
   if(m==-2){
     if(L.empty()){emit(13,0,0,0);R.push_front(0);m=-1;continue;}
     int u=L.back();L.pop_back();
     if(u==0){emit(12,0,0,0);R.push_front(0);m=-1;}
     else{emit(14,u,0,u+1);R.push_front(u);}continue;
   }
   int g=R.empty()?-1:R[0];
   if(g==0){emit(1,m,0,1);R.pop_front();++m;continue;}
   if(g==1){
     R.pop_front();
     if(R.empty())emit(3,m,0,3);
     else{if(R[0]==0){printf("bad %d %llu %d\n",i,(unsigned long long)t+2,m);bad=true;break;}emit(2,m,R[0]-1,3);--R[0];}
     m+=3;continue;
   }
   if(g==2){
     R.pop_front();L.push_back(m+1);
     if(!R.empty()&&R[0]==0){
       R.pop_front();if(R.empty())emit(7,m,0,5);else{emit(6,m,R[0],5);++R[0];}R.push_front(0);
     }else{
       L.push_back(0);L.push_back(0);
       if(R.empty())emit(5,m,0,3);else{emit(4,m,R[0]-1,3);--R[0];}
     }m=-1;continue;
   }
   if(g==-1)emit(m==0?9:11,m,0,m==0?7:m+8);
   else{emit(m==0?8:10,m,g-3,m==0?7:m+8);R[0]-=3;}
   R.push_front(1);R.push_front(m);m=m==0?-1:-2;
 }
 if(!bad||s.size()!=48672584||t+2!=136333196||lids.size()!=242)return 3;
 // Independently replay the primitive six-state table.
 {
   const int tab[12]={7,24,11,7,13,3,14,17,5,20,18,20};
   std::vector<uint8_t> tape(20000000);
   int h=10000000,q=0;uint64_t k=0;
   for(;k<=t+2;++k){
     int c=tab[2*q+tape[h]];
     if(c==24)break;
     tape[h]=(c>>1)&1;h+=(c&1)?1:-1;q=c>>2;
     if(h<0||h>=int(tape.size()))return 4;
   }
   if(k!=t+2||q!=0||tape[h]!=1)return 5;
 }
 // Re-Pair with explicit occurrence lists. Stop once all pairs are unique,
 // then balance the remaining concatenation tree.
 const int N=s.size();
 std::vector<int>prev(N),next(N),op(N,-1),on(N,-1),pid(N,-1);
 for(int i=0;i<N;++i){prev[i]=i-1;next[i]=i+1<N?i+1:-1;}
 std::vector<P> pairs;pairs.reserve(100000);
 std::unordered_map<uint64_t,int> ids;ids.reserve(100000);
 std::vector<int>dirty;int round=0;
 auto touch=[&](int p){if(pairs[p].stamp!=round){pairs[p].stamp=round;dirty.push_back(p);}};
 auto key=[](uint32_t a,uint32_t b){return (uint64_t(a)<<32)|b;};
 auto add=[&](int i){
   if(i<0||next[i]<0)return;
   uint64_t k=key(s[i],s[next[i]]);
   auto it=ids.find(k);int p;
   if(it==ids.end()){p=pairs.size();ids.emplace(k,p);pairs.push_back(P{k});}else p=it->second;
   auto &v=pairs[p];pid[i]=p;op[i]=-1;on[i]=v.head;if(v.head>=0)op[v.head]=i;v.head=i;++v.cnt;touch(p);
 };
 auto rem=[&](int i){
   if(i<0||pid[i]<0)return;
   int p=pid[i];auto &v=pairs[p];
   if(op[i]>=0)on[op[i]]=on[i];else v.head=on[i];
   if(on[i]>=0)op[on[i]]=op[i];pid[i]=-1;--v.cnt;touch(p);
 };
 for(int i=0;i+1<N;++i)add(i);
 using Q=std::pair<int,int>;std::priority_queue<Q>q;
 for(int p:dirty)q.emplace(pairs[p].cnt,p);dirty.clear();
 int ns=lids.size(),remain=N;
 while(remain>1){
   while(!q.empty()&&q.top().first!=pairs[q.top().second].cnt)q.pop();
   if(q.empty()||q.top().first<1)return 6;
   auto [count,p]=q.top();q.pop();if(count==1)break;++round;
   auto k=pairs[p].key;int a=k>>32,b=k&0xffffffff,c=ns++;
   printf("join %d %d %d\n",c,a,b);
   while(pairs[p].head>=0){
     int i=pairs[p].head,j=next[i],l=prev[i],r=next[j];
     rem(l);rem(i);rem(j);s[i]=c;next[i]=r;if(r>=0)prev[r]=i;
     add(l);add(i);--remain;
   }
   for(int v:dirty)if(pairs[v].cnt)q.emplace(pairs[v].cnt,v);dirty.clear();
 }
 std::vector<int>x;for(int i=0;i>=0;i=next[i])x.push_back(s[i]);
 while(x.size()>1){
   size_t w=0;for(size_t i=0;i<x.size();i+=2){
     if(i+1==x.size()){x[w++]=x[i];break;}
     printf("join %d %d %d\n",ns,x[i],x[i+1]);x[w++]=ns++;
   }x.resize(w);
 }
 printf("root %d\n",x[0]);
 return 0;
}
