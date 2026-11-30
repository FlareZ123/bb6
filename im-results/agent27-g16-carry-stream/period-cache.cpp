// Fixed-anchor G16 search with bounded exact period-output caching.
// Reuses native.cpp's checked arithmetic and fused word transducer.
#define main original_g16_main
#include "native.cpp"
#undef main
#include <fstream>
#include <sstream>
#include <filesystem>

struct PeriodSearch : Search {
  std::size_t eventIndex=0,split=4,maxRecords=25000000,recordCount=0;
  std::size_t maxDiskRecords=125000000,diskRecords=0;
  uint64_t diskHits=0; I baseMass=0,periodMass=0;
  std::string cacheDir; bool stoppedByWork=false;
  uint64_t logical=0,cacheHits=0,cacheMisses=0,periods=0;
  std::size_t target=100;
  std::string checkpoint;
  struct Cached {std::vector<I> end; Word output;};
  std::map<std::vector<I>,Cached> cache;
  struct DiskCached {std::vector<I> end; I len,tail; std::size_t count; std::string file;};
  std::map<std::vector<I>,DiskCached> disk;
  I tailMass(){I z=0;for(auto x:tail)z=plus(z,x);return z;}
  void checkMass(){if(tailMass()!=plus(baseMass,times(I(periods),periodMass)))throw std::logic_error("fixed-anchor boundary mass");}
  Word readDisk(const DiskCached &d){
    Word w;w.len=d.len;w.tail=d.tail;w.ev.resize(d.count);
    std::ifstream f(d.file,std::ios::binary);
    if(!f)throw std::runtime_error("disk cache open");
    if(d.count)f.read(reinterpret_cast<char*>(w.ev.data()),std::streamsize(d.count*sizeof(Event)));
    if(!f||f.peek()!=std::char_traits<char>::eof())throw std::runtime_error("disk cache read");
    return w;
  }
  void storeDisk(std::vector<I> key,std::vector<I> end,const Word &w){
    if(cacheDir.empty()||w.ev.size()>maxDiskRecords-diskRecords||disk.size()>=100000)return;
    std::string file=cacheDir+"/"+std::to_string(disk.size())+".bin";
    std::ofstream f(file,std::ios::binary|std::ios::trunc);
    if(!f)throw std::runtime_error("disk cache create");
    if(!w.ev.empty())f.write(reinterpret_cast<const char*>(w.ev.data()),std::streamsize(w.ev.size()*sizeof(Event)));
    f.close();if(!f)throw std::runtime_error("disk cache write");
    diskRecords+=w.ev.size();disk.emplace(std::move(key),DiskCached{std::move(end),w.len,w.tail,w.ev.size(),std::move(file)});
  }

  void printEvent(I at,I Q,std::size_t size,unsigned v,I odd){
    std::cout<<"{\"type\":\"event\",\"index\":"<<eventIndex
      <<",\"t\":\""<<dec(at)<<"\",\"P\":\""<<dec(minus(Q,2))
      <<"\",\"m\":"<<size<<",\"v\":"<<v<<",\"odd\":\""<<dec(odd)
      <<"\",\"hit\":"<<(odd==1?"true":"false")
      <<",\"logical\":"<<logical<<",\"work\":"<<work<<"}"<<std::endl;
  }
  bool top(I at,I Q){
    I w=Q;unsigned v=0;
    while(w>0&&!(w&1)){w/=2;++v;}
    ++eventIndex;printEvent(at,Q,depth+tail.size(),v,w);
    if(w<1)throw std::logic_error("nonpositive top parameter");
    if(w==1||eventIndex==target){t=at;return false;}
    tail.pop_back();I q=Q;
    for(unsigned j=0;j<v;j++){q/=2;tail.push_back(q);}
    tail.push_back(plus(w,5)/2);tail.push_back(minus(w,1)/2);
    return true;
  }

  // Same original reanchor mechanism, but never attempt to exceed requested depth.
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
  bool initialize(std::size_t wanted){
    s={Word{},std::make_shared<Word>(Word{1,0,{{0,2,0}}})};tail={9,10};
    reanchorTo(wanted);
    while(depth<wanted){
      auto z=next();if(!z.hitEvent)throw std::runtime_error("anchor not reached");
      I at=plus(t,z.dt);
      if(!top(at,z.Q))return false;
      t=at;s=after(s,z.dt);reanchorTo(wanted);
    }
    checkPeriod(*s.q);
    baseMass=plus(tailMass(),mass(s.p));periodMass=mass(*s.q);
    std::cout<<"{\"type\":\"fixed-anchor\",\"t\":\""<<dec(t)
      <<"\",\"depth\":"<<depth<<",\"index\":"<<eventIndex
      <<",\"period\":\""<<dec(s.q->len)<<"\",\"carries\":"<<s.q->ev.size()
      <<",\"prefix\":\""<<dec(s.p.len)<<"\"}"<<std::endl;
    return true;
  }

  // Consume an exact word into the upper stack at offset k.  The lower k
  // ordinary states may already be at the end of this word; no upper action
  // can affect them.  Every top event is still emitted at its original time.
  bool upper(const Word&w,std::size_t k,I base){
    for(const auto&e:w.ev){
      tail[k]=plus(tail[k],e.add);I c=e.k;
      for(std::size_t i=k;i<tail.size();++i){
        if(i+1==tail.size()){
          if(!top(plus(plus(base,e.at),1),plus(plus(tail[i],c),4)))return false;
          break;
        }
        I r=plus(tail[i],c);
        if(tail[i]<2||r<0)throw std::logic_error("upper ordinary state");
        if(r&1){tail[i]=plus(r,9)/2;tail[i+1]=plus(tail[i+1],plus(r,3)/2);break;}
        tail[i]=plus(r/2,2);c=minus(r/2,2);
      }
    }
    tail[k]=plus(tail[k],w.tail);
    return true;
  }
  bool onePeriod(){
    const auto&w=*s.q;
    if(w.ev.size()>maxDirect-logical)return false;
    if(tail.size()<=split){
      logical+=w.ev.size();
      if(!upper(w,0,t))return false;
    }else{
      std::vector<I> key(tail.begin(),tail.begin()+split);
      auto it=cache.find(key);
      if(it!=cache.end()){
        logical+=w.ev.size();++cacheHits;
        std::copy(it->second.end.begin(),it->second.end.end(),tail.begin());
        if(!upper(it->second.output,split,t))return false;
      }else if(auto di=disk.find(key);di!=disk.end()){
        logical+=w.ev.size();++diskHits;
        auto out=readDisk(di->second);
        std::copy(di->second.end.begin(),di->second.end.end(),tail.begin());
        if(!upper(out,split,t))return false;
      }else{
        if(work>maxWork||w.ev.size()>maxWork-work){stoppedByWork=true;return false;}
        logical+=w.ev.size();++cacheMisses;
        auto end=key;
        Word out=run(w,end,w.ev.size(),work);
        I before=mass(w),after=mass(out);
        for(std::size_t i=0;i<split;++i){before=plus(before,key[i]);after=plus(after,end[i]);}
        if(before!=after)throw std::logic_error("block mass invariant");
        std::copy(end.begin(),end.end(),tail.begin());
        if(!upper(out,split,t))return false;
        if(out.ev.size()<=maxRecords-recordCount&&cache.size()<100000){
          out.ev.shrink_to_fit();
          recordCount+=out.ev.size();cache.emplace(std::move(key),Cached{std::move(end),std::move(out)});
        }else storeDisk(std::move(key),std::move(end),out);
      }
    }
    t=plus(t,w.len);++periods;checkMass();return true;
  }
  void save(){
    checkMass();
    // A checkpoint is a complete upper state at an unrotated anchor-period boundary.
    // The original anchor must be deterministically reconstructed before resuming.
    if(!checkpoint.empty()){
      std::ofstream f(checkpoint,std::ios::app);
      if(!f)throw std::runtime_error("checkpoint open");
      f<<eventIndex<<" "<<dec(t)<<" "<<periods<<" "<<logical<<" "<<depth<<" "<<dec(s.q->len)<<" "<<s.q->ev.size()<<" "<<tail.size();
      for(auto x:tail)f<<" "<<dec(x);
      f<<"\n";if(!f)throw std::runtime_error("checkpoint write");
    }
    std::cout<<"{\"type\":\"period-boundary\",\"index\":"<<eventIndex
      <<",\"t\":\""<<dec(t)<<"\",\"periods\":"<<periods
      <<",\"logical\":"<<logical<<",\"work\":"<<work
      <<",\"cacheHits\":"<<cacheHits<<",\"cacheMisses\":"<<cacheMisses
      <<",\"cacheRecords\":"<<recordCount<<",\"diskHits\":"<<diskHits<<",\"diskRecords\":"<<diskRecords<<"}"<<std::endl;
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
    std::string ts,ps,x;std::size_t d,c,size;uint64_t p,l;std::size_t i;
    if(!(row>>i>>ts>>p>>l>>d>>ps>>c>>size))throw std::runtime_error("checkpoint header");
    if(d!=depth||parse(ps)!=s.q->len||c!=s.q->ev.size()||i<eventIndex||size==0)throw std::runtime_error("checkpoint anchor mismatch");
    I start=plus(t,s.p.len);
    if(parse(ts)!=plus(start,times(I(p),s.q->len)))throw std::runtime_error("checkpoint clock mismatch");
    if(U(p)*U(c)+U(s.p.ev.size())!=U(l))throw std::runtime_error("checkpoint carry count mismatch");
    std::vector<I> restored;
    for(std::size_t k=0;k<size;++k){if(!(row>>x))throw std::runtime_error("checkpoint tail");I a=parse(x);if(a<(k+1==size?1:2))throw std::runtime_error("checkpoint state");restored.push_back(a);}
    if(row>>x)throw std::runtime_error("checkpoint trailing data");
    tail=std::move(restored);eventIndex=i;t=parse(ts);periods=p;logical=l;
    checkMass();
    if(eventIndex>=target)throw std::runtime_error("checkpoint already at target");
  }
  void solveCached(std::size_t wanted,const std::string&resumeFile){
    if(!initialize(wanted))return;
    if(!resumeFile.empty())resume(resumeFile);
    else{
      if(s.p.ev.size()>maxDirect)throw std::runtime_error("prefix exceeds carry limit");
      logical=s.p.ev.size();
      if(!upper(s.p,0,t))return;
      t=plus(t,s.p.len);
    }
    if(s.q->ev.empty()){std::cout<<"{\"type\":\"silent-anchor\"}"<<std::endl;return;}
    save();
    while(eventIndex<target&&logical<=maxDirect&&s.q->ev.size()<=maxDirect-logical){
      if(!onePeriod()){if(stoppedByWork){save();std::cout<<"{\"type\":\"work-cutoff\"}"<<std::endl;}return;}
      if(periods%16==0)save();
    }
    save();
  }
};
int main(int argc,char**argv){
 try{
  PeriodSearch g;
  std::size_t wanted=argc>1?std::stoull(argv[1]):71;
  if(argc>2)g.split=std::stoull(argv[2]);
  if(argc>3)g.maxDirect=std::stoull(argv[3]);
  if(argc>4)g.maxRecords=std::stoull(argv[4]);
  if(argc>5)g.target=std::stoull(argv[5]);
  if(argc>6)g.checkpoint=argv[6];
  std::string resumeFile=argc>7?argv[7]:"";
  if(argc>8)g.cacheDir=argv[8];
  if(argc>9)g.maxDiskRecords=std::stoull(argv[9]);
  if(!g.cacheDir.empty())std::filesystem::create_directories(g.cacheDir);
  g.cap=8000000;g.maxWork=12000000000ULL;
  if(!wanted||!g.split||!g.target)throw std::runtime_error("zero argument");
  g.solveCached(wanted,resumeFile);
 }catch(const std::exception&e){std::cerr<<"STOP: "<<e.what()<<"\n";return 2;}
}
