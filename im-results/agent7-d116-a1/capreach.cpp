// Exact reachability of the nondeterministic clipped-token system.
#include <bits/stdc++.h>
using namespace std;
using U=uint32_t; using Q=uint64_t;
struct Word {U a,tail;};
struct Conf {U l,r,parent; bool e;};
int main(int argc,char**argv){
 int K=argc>1?atoi(argv[1]):5; U lim=argc>2?stoul(argv[2]):2000000;
 if(K<4||K>65535||lim>=0x7fffffffu)return 2;
 vector<Word>w{{0,0}}; unordered_map<Q,U> wi;
 auto push=[&](U a,U t){Q k=(Q(a)<<32)|t;auto f=wi.find(k);if(f!=wi.end())return f->second;U i=w.size();wi.emplace(k,i);w.push_back({a,t});return i;};
 auto cap=[&](U a){return min(a,U(K));};
 auto bump=[&](U l){return l?push(1,push(cap(w[l].a+1),w[l].tail)):push(1,push(1,0));};
 auto good=[&](U r){return !r||w[r].a!=0;};
 vector<Conf>q; unordered_set<Q> seen;
 auto add=[&](bool e,U l,U r,U p){if(l>=0x80000000u||r>=0x80000000u)abort();Q k=(Q(e)<<62)|(Q(l)<<31)|r;if(seen.insert(k).second)q.push_back({l,r,p,e});};
 auto outword=[&](U x){cout<<'[';while(x){cout<<w[x].a;x=w[x].tail;if(x)cout<<',';}cout<<']';};
 add(false,0,0,0xffffffffu);
 for(U i=0;i<q.size() && i<lim;i++){
  auto [l,r,par,e]=q[i]; bool stepped=false;
  auto go=[&](bool E,U L,U R){stepped=true;add(E,L,R,i);};
  if(e){
   if(!l)go(false,push(1,0),r);
   else if(w[l].a==2)go(false,bump(w[l].tail),r);
   else if(w[l].a!=0&&good(r))go(true,w[l].tail,push(w[l].a,r));
  }else if(!r)go(true,l,push(1,0));
  else {
   auto [a,g]=w[r];
   if(a==3){if(good(g))go(false,push(3,l),g);}
   else if(a==2)go(true,l,push(1,push(0,g)));
   else if(a>=4){for(U c=a-2;c<=(a==U(K)?a:a-2);c++)go(true,l,push(1,push(c,g)));}
   else if(a==1){
    if(!g)go(false,bump(l),0);
    else{auto [b,t]=w[g];
     if(b==0){if(!t)go(true,l,0);else go(true,l,push(cap(w[t].a+3),w[t].tail));}
     else if(b==1){if(good(t))go(false,push(3,l),t);}
     else if(b==2)go(false,bump(l),push(1,t));
     else if(b==3){if(good(t))go(false,push(1,push(3,l)),t);}
     else for(U c=b-1;c<=(b==U(K)?b:b-1);c++)go(false,bump(l),push(c,t));
    }
   }
  }
  if(!stepped){vector<U>path;for(U j=i;j!=0xffffffffu;j=q[j].parent)path.push_back(j);reverse(path.begin(),path.end());
   cout<<"DEAD cap="<<K<<" distance="<<path.size()-1<<" visited="<<q.size()<<"\n";
   for(U j:path){auto [L,R,p,E]=q[j];cout<<(E?'E':'A')<<' ';outword(L);cout<<' ';outword(R);cout<<'\n';}return 0;}
  if(i && i%1000000==0)cerr<<"progress "<<i<<" queued "<<q.size()<<" words "<<w.size()<<"\n";
 }
 cout<<(q.size()<=lim?"CLOSED FINITE":"LIMIT")<<" cap="<<K<<" visited="<<q.size()<<" words="<<w.size()<<" limit="<<lim<<'\n';
}
