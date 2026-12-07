// Exact hierarchical cache at the fixed periodic anchor. Each stage key is
// (immutable input block identity, initial ordinary state), not the full tail.
// Ranks refer to original anchor carry records, so event time is preserved.
#include <list>
#include <unordered_map>
#include <chrono>
#include <fstream>
#include <sstream>
#include <cstring>
#include <fcntl.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/statvfs.h>
#include <zstd.h>
#define main g16_unused_native_main
#include "../agent27-g16-carry-stream/native.cpp"
#undef main

struct MBlock {
  uint64_t id=0;
  I tail=0, mass=0;
  std::vector<uint32_t> rank;
  std::vector<I> u;
  size_t records() const { return u.size(); }
};
using BP=std::shared_ptr<const MBlock>;
struct Key {
  uint64_t id;
  I x;
  bool operator==(const Key& k) const {return id==k.id && x==k.x;}
};
struct KH {
  size_t operator()(const Key& k) const {
    U v=U(k.x);uint64_t a=uint64_t(v),b=uint64_t(v>>64);
    auto h=[](uint64_t x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);};
    return h(k.id)^h(a)^h(b+0x9e3779b97f4a7c15ULL);
  }
};
struct Stage {
  struct Entry {I end; BP out; std::list<Key>::iterator order;};
  std::unordered_map<Key,Entry,KH> cache;
  std::list<Key> lru;
  size_t limit=0,records=0;
  uint64_t hits=0,misses=0,scans=0,evictions=0;
  bool get(Key k,I &x,BP& out){
    auto it=cache.find(k); if(it==cache.end()){++misses;return false;}
    ++hits;lru.splice(lru.end(),lru,it->second.order);
    x=it->second.end;out=it->second.out;return true;
  }
  void put(Key k,I x,BP out){
    size_t n=out->records();if(n>limit)return;
    while(!lru.empty()&&(records>limit-n||cache.size()>=200000)){
      auto it=cache.find(lru.front());records-=it->second.out->records();
      cache.erase(it);lru.pop_front();++evictions;
    }
    lru.push_back(k);auto it=std::prev(lru.end());cache.emplace(k,Entry{x,out,it});records+=n;
  }
};

struct Hierarchy : Search {
  std::size_t eventIndex=0,split=16,target=100;
  uint64_t logical=0,periods=0,nextId=1,scans=0,maxScans=10000000000ULL;
  uint64_t additional=100000,seconds=300;
  I baseMass=0,periodMass=0;
  std::string checkpoint;
  std::vector<Stage> stages;
  size_t fusedWidth=0,fusedBudget=0,fusedRecords=0;
  uint64_t fusedHits=0,fusedMisses=0;
  struct FusedEntry {std::vector<I> end; BP out;};
  std::map<std::vector<I>,FusedEntry> fusedCache;
  // A second fused tier uses exact immutable blocks with 24-bit original
  // ranks and 96-bit masses. Disk-backed mmap keeps the cache evictable
  // without throwing away expensive phase computations.
  struct PackedEntry {
    std::vector<I> end;
    size_t off=0,n=0,bytes=0;
    bool compressed=false;
    I tail=0;
  };
  size_t packedWidth=0,packedCap=0,packedUsed=0;
  uint64_t packedHits=0,packedMisses=0,packedOversize=0;
  uint64_t packedRawBytes=0,packedCompressedEntries=0,packedRawEntries=0;
  bool packedZstd=false;
  std::vector<unsigned char> packedScratch,packedEncoded;
  std::string packedFile;
  int packedFd=-1;
  unsigned char* packedMap=nullptr;
  std::map<std::vector<I>,PackedEntry> packedCache;
  ~Hierarchy(){
    if(packedMap)munmap(packedMap,packedCap);
    if(packedFd>=0)close(packedFd);
    if(!packedFile.empty())unlink(packedFile.c_str());
  }
  static constexpr size_t packedStride=15;
  static bool encodable(I u,uint32_t rank){
    return u>=0 && (U(u)>>96)==0 && rank<(1u<<24);
  }
  static void encode(unsigned char* p,I u,uint32_t rank){
    if(!encodable(u,rank))throw std::logic_error("packed range");
    uint64_t lo=uint64_t(U(u));uint32_t hi=uint32_t(U(u)>>64);
    // Hosted Linux runner is little-endian; explicit byte layout for ranks.
    std::memcpy(p,&lo,8);std::memcpy(p+8,&hi,4);
    p[12]=rank&255;p[13]=(rank>>8)&255;p[14]=(rank>>16)&255;
  }
  static std::pair<I,uint32_t> decode(const unsigned char* p){
    uint64_t lo;uint32_t hi;std::memcpy(&lo,p,8);std::memcpy(&hi,p+8,4);
    return {I((U(hi)<<64)|lo),uint32_t(p[12])|(uint32_t(p[13])<<8)|(uint32_t(p[14])<<16)};
  }
  // Encode strictly increasing anchor ranks as deltas. The underlying
  // fixed-size 96-bit mass/24-bit delta representation is lossless.
  static bool encodeBlock(BP b,std::vector<unsigned char>& raw){
    if(b->records()>SIZE_MAX/packedStride)return false;
    raw.resize(b->records()*packedStride);uint32_t prev=0;
    for(size_t j=0;j<b->records();++j){
      uint32_t rank=b->rank[j];
      if((j&&rank<=prev)||!encodable(b->u[j],rank))return false;
      encode(raw.data()+j*packedStride,b->u[j],rank-prev);prev=rank;
    }
    return true;
  }
  static const unsigned char* decodeBlock(const unsigned char* p,size_t bytes,size_t n,
      bool compressed,std::vector<unsigned char>& raw){
    if(n>SIZE_MAX/packedStride)throw std::logic_error("packed block overflow");
    size_t expected=n*packedStride;
    if(!compressed){if(bytes!=expected)throw std::logic_error("packed raw length");return p;}
    raw.resize(expected);
    size_t got=ZSTD_decompress(raw.data(),raw.size(),p,bytes);
    if(ZSTD_isError(got)||got!=expected)throw std::logic_error("packed zstd decode");
    return raw.data();
  }
  static size_t compressBlock(const std::vector<unsigned char>& raw,
      std::vector<unsigned char>& encoded){
    if(raw.empty())return 0;
    encoded.resize(ZSTD_compressBound(raw.size()));
    size_t got=ZSTD_compress(encoded.data(),encoded.size(),raw.data(),raw.size(),1);
    if(ZSTD_isError(got))throw std::logic_error("packed zstd encode");
    return got;
  }
  void initPacked(){
    if(!packedWidth)return;
    if(!fusedWidth||packedWidth<=fusedWidth||packedFile.empty()||!packedCap)
      throw std::runtime_error("invalid packed tier");
    uint16_t endian=1;if(*reinterpret_cast<unsigned char*>(&endian)!=1)
      throw std::runtime_error("packed cache requires little-endian host");
    struct statvfs v{};
    if(statvfs("/tmp",&v)!=0)throw std::runtime_error("disk space query");
    U free=U(v.f_bavail)*v.f_frsize;
    if(free<=1073741824ULL)throw std::runtime_error("packed cache disk reserve");
    if(U(packedCap)+1073741824ULL>free)packedCap=size_t(free-1073741824ULL);
    std::cout<<"{\"type\":\"packed-capacity\",\"bytes\":"<<packedCap
             <<",\"disk_free\":"<<dec(I(free))<<"}"<<std::endl;
    packedFd=open(packedFile.c_str(),O_CREAT|O_TRUNC|O_RDWR,0600);
    if(packedFd<0||ftruncate(packedFd,off_t(packedCap)))throw std::runtime_error("packed cache allocation");
    void* p=mmap(nullptr,packedCap,PROT_READ|PROT_WRITE,MAP_SHARED,packedFd,0);
    if(p==MAP_FAILED)throw std::runtime_error("packed mmap");
    packedMap=static_cast<unsigned char*>(p);
    madvise(packedMap,packedCap,MADV_SEQUENTIAL);
  }
  std::chrono::steady_clock::time_point begin;
  I tailMass(){I z=0;for(auto x:tail)z=plus(z,x);return z;}
  void checkMass(){if(tailMass()!=plus(baseMass,times(I(periods),periodMass)))throw std::logic_error("boundary mass");}
  bool top(I at,I Q){
    if(Q<1)throw std::logic_error("top gate nonpositive");
    I w=Q;unsigned v=0;while(!(w&1)){w/=2;++v;}
    ++eventIndex;
    std::cout<<"{\"type\":\"event\",\"index\":"<<eventIndex
      <<",\"t\":\""<<dec(at)<<"\",\"P\":\""<<dec(minus(Q,2))
      <<"\",\"m\":"<<depth+tail.size()<<",\"v\":"<<v<<",\"odd\":\""<<dec(w)
      <<"\",\"hit\":"<<(w==1?"true":"false")<<"}"<<std::endl;
    if(w==1||eventIndex==target){t=at;return false;}
    tail.pop_back();I q=Q;
    for(unsigned j=0;j<v;j++){q/=2;tail.push_back(q);}
    tail.push_back(plus(w,5)/2);tail.push_back(minus(w,1)/2);return true;
  }
  void reanchorTo(std::size_t wanted){
    while(tail.size()>1&&depth<wanted){
      bool ok=false;
      for(auto k:std::vector<std::size_t>{1,2,3,4,6,8}){
        if(k>=tail.size()||k>wanted-depth||failed.count(k))continue;
        try{
          std::vector<I> lower(tail.begin(),tail.begin()+k);
          auto z=lift(s,std::move(lower));s=std::move(z);
          tail.erase(tail.begin(),tail.begin()+k);depth+=k;failed.clear();ok=true;break;
        }catch(const Limit&){failed.insert(k);}
      }
      if(!ok)break;
    }
  }
  bool initialize(size_t wanted){
    s={Word{},std::make_shared<Word>(Word{1,0,{{0,2,0}}})};tail={9,10};
    reanchorTo(wanted);
    while(depth<wanted){
      auto z=next();if(!z.hitEvent)throw std::runtime_error("anchor not reached");
      I at=plus(t,z.dt);if(!top(at,z.Q))return false;
      t=at;s=after(s,z.dt);reanchorTo(wanted);
    }
    checkPeriod(*s.q);baseMass=plus(tailMass(),mass(s.p));periodMass=mass(*s.q);
    std::cout<<"{\"type\":\"fixed-anchor\",\"t\":\""<<dec(t)<<"\",\"depth\":"<<depth
      <<",\"index\":"<<eventIndex<<",\"period\":\""<<dec(s.q->len)
      <<"\",\"carries\":"<<s.q->ev.size()<<",\"prefix\":\""<<dec(s.p.len)<<"\"}"<<std::endl;
    return true;
  }
  BP convert(const Word& w){
    if(w.ev.size()>UINT32_MAX)throw std::runtime_error("anchor rank overflow");
    auto b=std::make_shared<MBlock>();b->id=nextId++;b->tail=w.tail;b->mass=mass(w);
    b->rank.reserve(w.ev.size());b->u.reserve(w.ev.size());
    for(size_t j=0;j<w.ev.size();++j){const auto&e=w.ev[j];I u=plus(plus(e.k,e.add),6);
      if(u<4)throw std::logic_error("invalid grouped mass");
      b->rank.push_back(uint32_t(j));b->u.push_back(u);}
    return b;
  }
  // Exact grouped transduction of one block, retaining only event ranks.
  BP layer(BP in,I& x,Stage& stage){
    Key key{in->id,x};BP cached;if(stage.get(key,x,cached))return cached;
    auto b=std::make_shared<MBlock>();b->id=nextId++;
    I original=x,pending=0,total=0;
    b->u.reserve(in->records()/2+16);b->rank.reserve(in->records()/2+16);
    scans+=in->records();stage.scans+=in->records();
    for(size_t j=0;j<in->records();++j){
      I z=plus(x,in->u[j]);if(x<2||z<4)throw std::logic_error("ordinary state");
      bool odd=z&1;I y=plus(z,odd?3:-2)/2;
      I m=minus(z,y);x=y;
      pending=plus(pending,m);
      if(!odd){b->rank.push_back(in->rank[j]);b->u.push_back(pending);total=plus(total,pending);pending=0;}
    }
    x=plus(x,in->tail);b->tail=pending;b->mass=plus(total,pending);
    if(plus(original,in->mass)!=plus(x,b->mass))throw std::logic_error("layer flux");
    b->rank.shrink_to_fit();b->u.shrink_to_fit();
    stage.put(key,x,b);return b;
  }
  // Fused transducer of k ordinary layers. The only interlayer
  // communication is a carry or passive addition; pending output groups
  // are accumulated only at the final layer.
  BP fusedRun(BP in,std::vector<I>& xs){
    if(xs.empty())throw std::logic_error("empty fused layer");
    I before=in->mass;for(I x:xs)before=plus(before,x);
    auto b=std::make_shared<MBlock>();b->id=nextId++;
    size_t reserve=in->records();for(size_t i=0;i<xs.size();++i)reserve=reserve/2+8;
    b->rank.reserve(reserve);b->u.reserve(reserve);
    I pending=0,total=0;
    scans+=in->records();
    for(size_t j=0;j<in->records();++j){
      I u=in->u[j];
      for(size_t i=0;i<xs.size();++i){
        I z=plus(xs[i],u);if(xs[i]<2||z<4)throw std::logic_error("fused ordinary state");
        bool odd=z&1;I y=plus(z,odd?3:-2)/2;
        u=minus(z,y);xs[i]=y;
        if(i+1==xs.size()){
          pending=plus(pending,u);
          if(!odd){b->rank.push_back(in->rank[j]);b->u.push_back(pending);total=plus(total,pending);pending=0;}
          break;
        }
        if(odd){xs[i+1]=plus(xs[i+1],u);break;}
      }
    }
    xs[0]=plus(xs[0],in->tail);b->tail=pending;b->mass=plus(total,pending);
    I after=b->mass;for(I x:xs)after=plus(after,x);
    if(before!=after)throw std::logic_error("fused flux");
    b->rank.shrink_to_fit();b->u.shrink_to_fit();return b;
  }
  BP fusedAnchor(BP root){
    if(fusedWidth>=tail.size())throw std::logic_error("fused width");
    std::vector<I> key(tail.begin(),tail.begin()+fusedWidth);
    auto it=fusedCache.find(key);
    if(it!=fusedCache.end()){
      ++fusedHits;std::copy(it->second.end.begin(),it->second.end.end(),tail.begin());
      return it->second.out;
    }
    ++fusedMisses;auto xs=key;BP b=fusedRun(root,xs);
    std::copy(xs.begin(),xs.end(),tail.begin());
    if(b->records()<=fusedBudget-fusedRecords&&fusedCache.size()<100000){
      fusedRecords+=b->records();fusedCache.emplace(std::move(key),FusedEntry{std::move(xs),b});
    }
    return b;
  }
  // Exact deterministic cross-check against the prior timed sparse
  // transducer, including trailing passive mass and rank reconstruction.
  void selftest(){
    uint64_t rng=0x9e3779b97f4a7c15ULL;
    auto r=[&](){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;};
    for(int test=0;test<1000;++test){
      Word w;I at=0;size_t n=1+r()%128;
      for(size_t j=0;j<n;++j){at=plus(at,1+r()%10);w.ev.push_back({at,I(r()%300)-2,I(r()%100)});}
      w.len=at+1+r()%7;w.tail=r()%100;
      std::vector<I> a(1+r()%12);for(I& x:a)x=2+r()%300;
      auto b=a;uint64_t start=work;
      Word expected=run(w,a,w.ev.size(),start);
      BP actual=fusedRun(convert(w),b);
      if(a!=b||actual->tail!=expected.tail||actual->records()!=expected.ev.size())
        throw std::logic_error("fused regression state");
      for(size_t i=0;i<actual->records();++i){
        auto e=expected.ev[i];
        if(w.ev[actual->rank[i]].at!=e.at||actual->u[i]!=plus(plus(e.k,e.add),6))
          throw std::logic_error("fused regression signal");
      }
    }
    for(int test=0;test<10000;++test){
      I u=I((U(r()&0xffffffffULL)<<64)|r());uint32_t rank=r()&0xffffff;
      unsigned char p[packedStride];encode(p,u,rank);
      auto [v,q]=decode(p);
      if(u!=v||rank!=q)throw std::logic_error("packed roundtrip");
    }
    uint64_t compressedBytes=0,rawBytes=0;
    for(int test=0;test<1000;++test){
      auto b=std::make_shared<MBlock>();uint32_t rank=0;size_t n=1+r()%512;
      for(size_t j=0;j<n;++j){
        rank+=1+r()%1024;
        I u=(test&1)?I((U(r()&0xffffffffULL)<<64)|r()):I((U(12345)<<64)+(j%13)*17);
        b->rank.push_back(rank);b->u.push_back(u);
      }
      std::vector<unsigned char> raw,enc,decoded;
      if(!encodeBlock(b,raw))throw std::logic_error("block test encoding");
      size_t bytes=compressBlock(raw,enc);
      const auto* p=decodeBlock(enc.data(),bytes,n,true,decoded);
      if(decoded!=raw)throw std::logic_error("block zstd byte roundtrip");
      uint32_t prev=0;
      for(size_t j=0;j<n;++j){
        auto [u,d]=decode(p+j*packedStride);prev+=d;
        if(u!=b->u[j]||prev!=b->rank[j])throw std::logic_error("block semantic roundtrip");
      }
      rawBytes+=raw.size();compressedBytes+=bytes;
    }
    std::cout<<"1000 fused timed/mass differential tests, 10000 packed roundtrips, 1000 zstd delta block roundtrips passed; synthetic raw="<<rawBytes<<" compressed="<<compressedBytes<<std::endl;
  }
  bool upperRecord(I u,uint32_t rank,const Word& anchor,size_t k,I base){
    if(k>=tail.size())throw std::logic_error("upper offset");
      for(size_t i=k;i<tail.size();++i){
        I z=plus(tail[i],u);
        if(i+1==tail.size()){
          if(!top(plus(plus(base,anchor.ev[rank].at),1),minus(z,2)))return false;
          break;
        }
        if(tail[i]<2||z<4)throw std::logic_error("upper ordinary state");
        bool odd=z&1;I y=plus(z,odd?3:-2)/2;
        tail[i]=y;u=minus(z,y);
        if(odd){tail[i+1]=plus(tail[i+1],u);break;}
      }
    return true;
  }
  bool upper(BP b,const Word& anchor,size_t k,I base){
    for(size_t j=0;j<b->records();++j)
      if(!upperRecord(b->u[j],b->rank[j],anchor,k,base))return false;
    tail[k]=plus(tail[k],b->tail);return true;
  }
  bool packedPeriod(BP root,const Word& anchor,I base){
    if(packedWidth>=tail.size())throw std::logic_error("packed width");
    std::vector<I> key(tail.begin(),tail.begin()+packedWidth);
    auto it=packedCache.find(key);
    if(it!=packedCache.end()){
      ++packedHits;
      const auto& e=it->second;
      std::copy(e.end.begin(),e.end.end(),tail.begin());
      const unsigned char* p=decodeBlock(packedMap+e.off,e.bytes,e.n,e.compressed,packedScratch);
      uint32_t rank=0;
      for(size_t j=0;j<e.n;++j,p+=packedStride){
        auto [u,d]=decode(p);
        if((j&&d==0)||uint64_t(rank)+d>=anchor.ev.size())throw std::logic_error("packed rank delta");
        rank+=d;
        if(!upperRecord(u,rank,anchor,packedWidth,base))return false;
      }
      tail[packedWidth]=plus(tail[packedWidth],e.tail);return true;
    }
    ++packedMisses;
    // Lower-tier output carries retain original anchor ranks, including
    // the exact passive tail. Reuse it for all upper-tier phase variants.
    BP b=fusedAnchor(root);
    std::vector<I> xs(tail.begin()+fusedWidth,tail.begin()+packedWidth);
    b=fusedRun(b,xs);
    std::copy(xs.begin(),xs.end(),tail.begin()+fusedWidth);
    bool fits=encodeBlock(b,packedScratch);
    if(fits){
      size_t rawBytes=packedScratch.size(),bytes=rawBytes;
      const unsigned char* data=packedScratch.data();bool compressed=false;
      if(packedZstd&&rawBytes){
        size_t z=compressBlock(packedScratch,packedEncoded);
        if(z<bytes){bytes=z;data=packedEncoded.data();compressed=true;}
      }
      fits=bytes<=packedCap-packedUsed;
      if(fits){
        PackedEntry e;
        e.end.assign(tail.begin(),tail.begin()+packedWidth);
        e.off=packedUsed;e.n=b->records();e.tail=b->tail;e.bytes=bytes;e.compressed=compressed;
        if(bytes)std::memcpy(packedMap+packedUsed,data,bytes);
        packedUsed+=bytes;packedRawBytes+=rawBytes;
        if(compressed)++packedCompressedEntries;else ++packedRawEntries;
        packedCache.emplace(std::move(key),std::move(e));
      }
    }
    if(!fits)++packedOversize;
    return upper(b,anchor,packedWidth,base);
  }
  static I parse(const std::string&x){
    if(x.empty())throw std::runtime_error("empty decimal");
    I n=0;std::size_t j=x[0]=='-';
    if(j==x.size())throw std::runtime_error("invalid decimal");
    for(;j<x.size();++j){if(x[j]<'0'||x[j]>'9')throw std::runtime_error("invalid decimal");n=plus(times(n,10),x[j]-'0');}
    return x[0]=='-'?minus(0,n):n;
  }
  void resume(const std::string&file){
    std::ifstream f(file);std::string line,last;
    while(std::getline(f,line))if(!line.empty())last=line;
    if(last.empty())throw std::runtime_error("missing checkpoint");
    std::istringstream row(last);
    std::string ts,ps,x;size_t d,c,size,i;uint64_t p,l;
    if(!(row>>i>>ts>>p>>l>>d>>ps>>c>>size))throw std::runtime_error("checkpoint header");
    if(d!=depth||parse(ps)!=s.q->len||c!=s.q->ev.size()||i<eventIndex||size==0)throw std::runtime_error("checkpoint anchor mismatch");
    if(parse(ts)!=plus(plus(t,s.p.len),times(I(p),s.q->len)))throw std::runtime_error("checkpoint clock mismatch");
    if(U(p)*U(c)+U(s.p.ev.size())!=U(l))throw std::runtime_error("checkpoint carry count mismatch");
    std::vector<I> restored;
    for(size_t k=0;k<size;++k){if(!(row>>x))throw std::runtime_error("checkpoint tail");I a=parse(x);if(a<(k+1==size?1:2))throw std::runtime_error("checkpoint state");restored.push_back(a);}
    if(row>>x)throw std::runtime_error("checkpoint trailing data");
    tail=std::move(restored);eventIndex=i;t=parse(ts);periods=p;logical=l;checkMass();
  }
  void save(){
    checkMass();
    if(!checkpoint.empty()){
      std::ofstream f(checkpoint,std::ios::app);
      if(!f)throw std::runtime_error("checkpoint open");
      f<<eventIndex<<" "<<dec(t)<<" "<<periods<<" "<<logical<<" "<<depth<<" "<<dec(s.q->len)<<" "<<s.q->ev.size()<<" "<<tail.size();
      for(auto x:tail)f<<" "<<dec(x);f<<"\n";
      if(!f)throw std::runtime_error("checkpoint write");
    }
    std::cout<<"{\"type\":\"period-boundary\",\"index\":"<<eventIndex
      <<",\"t\":\""<<dec(t)<<"\",\"periods\":"<<periods<<",\"logical\":"<<logical
      <<",\"scans\":"<<scans<<",\"fused_hits\":"<<fusedHits<<",\"fused_misses\":"<<fusedMisses<<",\"fused_records\":"<<fusedRecords<<",\"packed_hits\":"<<packedHits<<",\"packed_misses\":"<<packedMisses<<",\"packed_bytes\":"<<packedUsed<<",\"packed_oversize\":"<<packedOversize<<",\"packed_raw_bytes\":"<<packedRawBytes<<",\"packed_compressed_entries\":"<<packedCompressedEntries<<",\"packed_raw_entries\":"<<packedRawEntries<<",\"stage_stats\":[";
    bool first=true;
    for(auto& q:stages){if(!first)std::cout<<",";first=false;
      std::cout<<"["<<q.hits<<","<<q.misses<<","<<q.scans<<","<<q.records<<","<<q.evictions<<"]";}
    std::cout<<"]}"<<std::endl;
  }
  void solveHierarchy(size_t wanted,std::string res,size_t budget){
    if(!initialize(wanted))return;
    if(!res.empty())resume(res);
    else{logical=s.p.ev.size();if(!upper(convert(s.p),s.p,0,t))return;t=plus(t,s.p.len);}
    if(s.q->ev.empty()){std::cout<<"{\"type\":\"silent-anchor\"}"<<std::endl;return;}
    BP root=convert(*s.q);stages.resize(split);initPacked();
    if(fusedWidth){fusedBudget=budget;budget=0;}
    // Capacity weights favor the expensive initial layers without starving
    // later layers. Record counts exclude the fixed input and transient block.
    std::vector<double> weights;double sum=0;
    for(size_t j=0;j<split;++j){double a=j<4?12.0:j<8?6.0:j<12?3.0:1.0;weights.push_back(a);sum+=a;}
    for(size_t j=0;j<split;++j)stages[j].limit=size_t(double(budget)*weights[j]/sum);
    begin=std::chrono::steady_clock::now();uint64_t start=periods;save();
    while(periods-start<additional&&eventIndex<target&&scans<maxScans&&
      std::chrono::steady_clock::now()-begin<std::chrono::seconds(seconds)){
      if(packedWidth&&packedWidth<tail.size()){
        if(!packedPeriod(root,*s.q,t))return;
      }else{
        BP b=root;size_t k=0;
        if(fusedWidth && fusedWidth<tail.size()){b=fusedAnchor(root);k=fusedWidth;}
        if(!fusedWidth)for(;k<split&&k+1<tail.size();++k){b=layer(b,tail[k],stages[k]);}
        if(!upper(b,*s.q,k,t))return;
      }
      logical+=s.q->ev.size();t=plus(t,s.q->len);++periods;
      if((periods-start)%128==0)save();
    }
    save();
  }
};

#ifndef G16_HIERARCHY_NO_MAIN
int main(int argc,char**argv){
 try {
  Hierarchy g;g.cap=8000000;g.maxWork=12000000000ULL;
  if(argc>1&&std::string(argv[1])=="--selftest"){g.selftest();return 0;}
  size_t depth=argc>1?std::stoull(argv[1]):71;
  if(argc>2)g.split=std::stoull(argv[2]);
  size_t budget=argc>3?std::stoull(argv[3]):120000000;
  if(argc>4)g.additional=std::stoull(argv[4]);
  if(argc>5)g.seconds=std::stoull(argv[5]);
  if(argc>6)g.checkpoint=argv[6];
  std::string resume=argc>7?argv[7]:"";
  if(argc>8)g.target=std::stoull(argv[8]);
  if(argc>9)g.fusedWidth=std::stoull(argv[9]);
  if(argc>10)g.maxScans=std::stoull(argv[10]);
  if(argc>11)g.packedWidth=std::stoull(argv[11]);
  if(argc>12)g.packedCap=std::stoull(argv[12]);
  if(argc>13)g.packedFile=argv[13];
  if(argc>14){std::string codec=argv[14];if(codec!="raw"&&codec!="zstd")throw std::runtime_error("invalid codec");g.packedZstd=codec=="zstd";}
  if(!depth||!g.split||!budget)throw std::runtime_error("zero argument");
  g.solveHierarchy(depth,resume,budget);
 }catch(const std::exception&e){std::cerr<<"STOP: "<<e.what()<<"\n";return 2;}
}

#endif // G16_HIERARCHY_NO_MAIN
