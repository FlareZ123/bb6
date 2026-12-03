// Exact normalized-head rank transducer, with rank-only disk retention.
// Untrusted computational search. The Lean source certificate is separate.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
#include <sys/resource.h>
using U=unsigned __int128;
using I=uint32_t;
using namespace std;
string dec(U x){if(!x)return "0";string s;while(x){s.push_back(char('0'+x%10));x/=10;}reverse(s.begin(),s.end());return s;}
U parse(const string&s){U x=0;for(char c:s){if(c<'0'||c>'9'||x>(~U(0)-(c-'0'))/10)throw runtime_error("invalid/overflow integer");x=x*10+(c-'0');}return x;}
uint64_t mix(uint64_t x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
uint64_t hashU(U u){return mix(uint64_t(u)^mix(uint64_t(u>>64)));}
void require(bool b,const char*s){if(!b)throw runtime_error(s);}
struct Limit:runtime_error{using runtime_error::runtime_error;};
struct Word{U h=0;I t=0;explicit operator bool()const{return t!=0;}};
struct Tail{U n=0,sum=0,v=0;uint64_t hash=0;I l=0,r=0,off=0;uint8_t size=0;};
struct Arena{
 size_t cap,poolcap;unsigned chunk;vector<Tail> ts{{}};vector<U> pool;vector<I> tab=vector<I>(16);
 Arena(size_t c,unsigned ch):cap(c),poolcap(c*size_t(ch)*2),chunk(ch){}
 const Tail& at(I i)const{return ts.at(i);}
 U len(Word w)const{return w?at(w.t).n+1:0;}
 U sum(Word w)const{return w?w.h+at(w.t).sum:0;}
 void rehash(){vector<I> a(tab.size()*2);for(I i=1;i<ts.size();i++){size_t p=at(i).hash&(a.size()-1);while(a[p])p=(p+1)&(a.size()-1);a[p]=i;}tab.swap(a);}
 void ensure(){if(ts.size()*10>=tab.size()*7)rehash();}
 I leaf(const U*us,unsigned n){
  require(n<chunk,"literal exceeds chunk");uint64_t h=mix(0xfaceULL+n);U s=0;for(unsigned i=0;i<n;i++){h=mix(h^hashU(us[i]));s+=us[i];}
  ensure();size_t p=h&(tab.size()-1);while(I i=tab[p]){auto&t=at(i);if(t.hash==h&&!t.l&&t.size==n&&(!n||equal(us,us+n,pool.data()+t.off)))return i;p=(p+1)&(tab.size()-1);}
  if(ts.size()>cap||pool.size()+n>poolcap||pool.size()+n>=numeric_limits<I>::max())throw Limit("tail/pool cap");
  Tail t;t.n=n;t.sum=s;t.hash=h;t.off=I(pool.size());t.size=uint8_t(n);if(n)pool.insert(pool.end(),us,us+n);
  I i=I(ts.size());ts.push_back(t);tab[p]=i;return i;
 }
 I join(I l,U v,I r){
  const auto&x=at(l);const auto&y=at(r);
  if(!x.l&&!y.l&&unsigned(x.size)+y.size+2<=chunk){
   array<U,64> u{};unsigned a=x.size,b=y.size;
   if(a)copy_n(pool.data()+x.off,a,u.data());u[a]=v;if(b)copy_n(pool.data()+y.off,b,u.data()+a+1);
   return leaf(u.data(),a+b+1);
  }
  uint64_t h=mix(mix(l)^hashU(v)^mix(uint64_t(r)+0x1234ULL));
  ensure();size_t p=h&(tab.size()-1);while(I i=tab[p]){auto&t=at(i);if(t.hash==h&&t.l==l&&t.r==r&&t.v==v)return i;p=(p+1)&(tab.size()-1);}
  if(ts.size()>cap)throw Limit("tail cap");Tail t;t.n=x.n+1+y.n;t.sum=x.sum+v+y.sum;t.v=v;t.l=l;t.r=r;t.hash=h;I i=I(ts.size());ts.push_back(t);tab[p]=i;return i;
 }
 Word word(const U*us,unsigned n){return n?Word{us[0],leaf(us+1,n-1)}:Word{};}
 Word cat(Word a,Word b){if(!a)return b;if(!b)return a;return{a.h,join(a.t,b.h,b.t)};}
 void seal(){vector<I>().swap(tab);}
 void flattenTail(I i,vector<U>&out)const{auto&t=at(i);if(!t.l){if(t.size)out.insert(out.end(),pool.data()+t.off,pool.data()+t.off+t.size);}else{flattenTail(t.l,out);out.push_back(t.v);flattenTail(t.r,out);}}
 vector<U> flatten(Word w)const{vector<U> a;if(w){a.push_back(w.h);flattenTail(w.t,a);}return a;}
};
struct Rank{U n=0,c=0;I l=0,r=0;uint64_t mask=0;};
static_assert(sizeof(Rank)==48);
struct Trans{U s=0,y=0,b=0;Word o{};I t=0;};
struct Engine{
 const Arena &in;Arena&out;FILE *rank;size_t cap;vector<Trans> tr{{}};vector<I> tab=vector<I>(16);uint64_t scalar=0;
 Engine(const Arena&a,Arena&b,FILE*f,size_t c):in(a),out(b),rank(f),cap(c){}
 uint64_t key(I t,U s)const{return mix(hashU(s)^mix(t));}
 void rehash(){vector<I>a(tab.size()*2);for(I i=1;i<tr.size();i++){auto&t=tr[i];size_t p=key(t.t,t.s)&(a.size()-1);while(a[p])p=(p+1)&(a.size()-1);a[p]=i;}tab.swap(a);}
 I lookup(I t,U s)const{size_t p=key(t,s)&(tab.size()-1);while(I i=tab[p]){if(tr[i].t==t&&tr[i].s==s)return i;p=(p+1)&(tab.size()-1);}return 0;}
 I get(I t,U s){
  if(I i=lookup(t,s))return i;
  const Tail&v=in.at(t);Trans a;a.t=t;a.s=s;Rank q;q.n=v.n+1;
  if(!v.l){array<U,64> groups{};unsigned c=0;
   for(unsigned j=0;j<=v.size;j++){U u=j?in.pool[v.off+j-1]:s,z=a.y+u;require(z>=3,"relaxed domain violated");bool odd=z&1;U y=(z+(odd?3:0)-(odd?0:2))/2;a.b+=z-y;a.y=y;scalar++;
    if(!odd){groups[c++]=a.b;a.b=0;q.mask|=uint64_t(1)<<j;}}
   a.o=out.word(groups.data(),c);q.c=c;
  }else{
   q.l=get(v.l,s);const Trans l=tr[q.l];q.r=get(v.r,l.y+v.v);const Trans r=tr[q.r];
   a.y=r.y;a.b=r.o?r.b:l.b+r.b;Word w=r.o;if(w)w.h+=l.b;a.o=out.cat(l.o,w);q.c=out.len(l.o)+out.len(r.o);
  }
  require(s+v.sum==a.y+a.b+out.sum(a.o),"flux mismatch");require(q.c==out.len(a.o),"rank count mismatch");
  if(tr.size()>cap||tr.size()>=numeric_limits<I>::max())throw Limit("transfer cap");
  if(tr.size()*10>=tab.size()*7)rehash();size_t p=key(t,s)&(tab.size()-1);while(tab[p])p=(p+1)&(tab.size()-1);
  I i=I(tr.size());tr.push_back(a);tab[p]=i;require(fwrite(&q,sizeof q,1,rank)==1,"rank write failed");return i;
 }
};
Rank readRank(FILE*f,I i){require(i!=0,"zero rank id");require(fseeko(f,off_t(i-1)*sizeof(Rank),SEEK_SET)==0,"rank seek");Rank q;require(fread(&q,sizeof q,1,f)==1,"rank read");return q;}
U selectRank(FILE*f,I i,U j){
 Rank q=readRank(f,i);require(j>=1&&j<=q.c,"rank out of range");U off=0;
 while(q.l){Rank l=readRank(f,q.l);if(j<=l.c)q=l;else{j-=l.c;off+=l.n;q=readRank(f,q.r);}}
 uint64_t b=q.mask;while(b){unsigned k=countr_zero(b);if(--j==0)return off+k+1;b&=b-1;}throw runtime_error("rank mask exhausted");
}
Word root(Arena&a,U k){U seed[]={25,18,75},one[]={64};Word p=a.word(one,1),r;while(k){if(k&1)r=a.cat(r,p);k>>=1;if(k)p=a.cat(p,p);}return a.cat(a.word(seed,3),r);}
vector<U> direct(const vector<U>&w,vector<U>&rank){vector<U>o;U x=0,b=0;for(size_t i=0;i<w.size();i++){U z=x+w[i];bool e=z&1;U y=(z+(e?3:0)-(e?0:2))/2;b+=z-y;x=y;if(!e){o.push_back(b);rank.push_back(i+1);b=0;}}return o;}
void test(){
 mt19937_64 rng(0xBB6);for(unsigned n=0;n<800;n++){unsigned ch=1+rng()%64;ch=max(ch,3u);Arena a(100000,ch),b(100000,ch);vector<U>w;Word r;
  unsigned N=1+rng()%300;for(unsigned j=0;j<N;j++){U u=3+rng()%1000;w.push_back(u);r=a.cat(r,a.word(&u,1));}
  vector<U> ranks;auto expected=direct(w,ranks);FILE*f=tmpfile();require(f,"tmpfile");a.seal();Engine e(a,b,f,100000);I i=e.get(r.t,r.h);require(fflush(f)==0,"flush");require(b.flatten(e.tr[i].o)==expected,"direct output mismatch");
  for(size_t j=0;j<ranks.size();j++)require(selectRank(f,i,j+1)==ranks[j],"direct rank mismatch");fclose(f);
 }cout<<"TEST_OK 800 independent direct words and all emitted ranks"<<endl;
}
struct Layer{string file;I root;U head,length;uint64_t records;};
int main(int argc,char**argv){
 try{
  test();if(argc==2&&string(argv[1])=="test")return 0;
  if(argc!=6){cerr<<"usage: native-rank K maxDepth cap chunk rank-dir\n";return 2;}
  U K=parse(argv[1]);require(K<=(U(1)<<120),"K too large for proven 128-bit mass budget");unsigned D=stoul(argv[2]),ch=stoul(argv[4]);size_t cap=stoull(argv[3]);require(ch>=3&&ch<=64&&cap>=1000&&cap<=20000000,"invalid chunk/cap");
  filesystem::create_directories(argv[5]);string dir=argv[5];Arena a(cap,ch);Word w=root(a,K);vector<Layer> layers;vector<U> heads{w.h};uint64_t disk=0;string stop="depth";
  for(unsigned d=0;d<D&&w;d++){
   a.seal();Arena out(cap,ch);string file=dir+"/rank-"+to_string(d)+".bin";FILE*f=fopen(file.c_str(),"w+b");require(f,"rank open");setvbuf(f,nullptr,_IOFBF,1<<20);
   auto t0=chrono::steady_clock::now();I i=0;uint64_t ntr=0,scalars=0;Word next;bool ok=false;
   try{Engine e(a,out,f,cap*2);i=e.get(w.t,w.h);next=e.tr[i].o;ntr=e.tr.size()-1;scalars=e.scalar;ok=true;}catch(const Limit&e){stop=e.what();}
   require(fclose(f)==0,"rank close");if(!ok){filesystem::remove(file);break;}
   disk+=ntr*sizeof(Rank);
   layers.push_back({file,i,next.h,out.len(next),ntr});
   struct rusage ru{};getrusage(RUSAGE_SELF,&ru);
   double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
   cout<<"LAYER {\"depth\":"<<d+1<<",\"length\":\""<<dec(out.len(next))<<"\",\"head\":\""<<dec(next.h)<<"\",\"tails\":"<<out.ts.size()-1<<",\"pool\":"<<out.pool.size()<<",\"transfers\":"<<ntr<<",\"scalar\":"<<scalars<<",\"diskBytes\":"<<disk<<",\"rssKiB\":"<<ru.ru_maxrss<<",\"seconds\":"<<dt<<"}"<<endl;
   w=next;a=move(out);if(w)heads.push_back(w.h);else stop="extinct";
   if(disk>7ULL*1024*1024*1024){stop="disk budget";break;}
  }
  vector<FILE*> files;for(auto&l:layers){FILE*f=fopen(l.file.c_str(),"rb");require(f,"rank reopen");files.push_back(f);}
  U previous=~U(0);bool hit=false;unsigned live=unsigned(heads.size()-1);
  for(unsigned d=0;d<heads.size();d++){U j=1;for(unsigned k=d;k>0;k--)j=selectRank(files[k-1],layers[k-1].root,j);U birth=j>3?j-3:0;
   if(d&&birth<previous)throw runtime_error("birth indices nonmonotone");
   if(heads[d]==6)hit=true;
   cout<<"BIRTH {\"depth\":"<<d<<",\"firstLive\":\""<<dec(birth)<<"\",\"head\":\""<<dec(heads[d])<<"\",\"new\":"<<(birth!=previous?"true":"false")<<"}"<<endl;previous=birth;
  }
  for(auto f:files)fclose(f);for(auto&l:layers)filesystem::remove(l.file);
  cout<<"RESULT {\"upper\":\""<<dec(K)<<"\",\"liveDepth\":"<<live<<",\"layers\":"<<layers.size()<<",\"stop\":\""<<stop<<"\",\"hit\":"<<(hit?"true":"false")<<",\"lastFirstLive\":\""<<dec(previous)<<"\",\"complete\":"<<(!w?"true":"false")<<",\"diskBytes\":"<<disk<<"}"<<endl;
 }catch(const exception&e){cerr<<"ERROR "<<e.what()<<endl;return 1;}
}
