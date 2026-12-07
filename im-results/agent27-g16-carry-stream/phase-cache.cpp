// Optional shared-phase final ordinary layer on Agent8's exact anchor solver.
#define G16_HIERARCHY_NO_MAIN
#include "../agent8-g16-stream/hierarchical-cache.cpp"
#include "phase-envelope.hpp"

struct PhaseHierarchy : Hierarchy {
  struct Entry {std::vector<I> end;size_t off=0;g16phase::Meta meta;};
  std::map<std::vector<I>,Entry> phaseCache;
  uint64_t parentRecords=0,replayRecords=0;
  bool replayPhase(const Entry& e,const Word& anchor,I base){
    size_t parent=packedWidth-1;I end=0,pending=0,initial=tail[parent];
    bool complete=g16phase::replay(e.meta,packedMap+e.off,initial,end,pending,
      [&](I u,uint32_t rank){
        if(rank>=anchor.ev.size())throw std::logic_error("phase anchor rank");
        ++replayRecords;return upperRecord(u,rank,anchor,packedWidth,base);
      });
    if(!complete)return false;
    tail[parent]=end;tail[packedWidth]=plus(tail[packedWidth],pending);return true;
  }
  bool phasePeriod(BP root,const Word& anchor,I base){
    size_t parent=packedWidth-1;
    if(parent<fusedWidth||packedWidth>=tail.size())throw std::logic_error("phase widths");
    std::vector<I> key(tail.begin(),tail.begin()+parent);
    auto it=phaseCache.find(key);
    if(it!=phaseCache.end()){
      ++packedHits;std::copy(it->second.end.begin(),it->second.end.end(),tail.begin());
      return replayPhase(it->second,anchor,base);
    }
    ++packedMisses;BP b=fusedAnchor(root);
    if(parent>fusedWidth){
      std::vector<I> xs(tail.begin()+fusedWidth,tail.begin()+parent);
      b=fusedRun(b,xs);std::copy(xs.begin(),xs.end(),tail.begin()+fusedWidth);
    }
    auto l=g16phase::layout(b->records(),b->mass);
    if(l.bytes>packedCap-packedUsed||phaseCache.size()>=100000){
      ++packedOversize;return upper(b,anchor,parent,base);
    }
    Entry e;e.end.assign(tail.begin(),tail.begin()+parent);e.off=packedUsed;
    e.meta=g16phase::encode(l,packedMap+e.off,b->records(),b->mass,b->tail,
      [&](size_t i){return b->u[i];},[&](size_t i){return b->rank[i];});
    packedUsed+=l.bytes;packedRawBytes+=l.bytes;++packedRawEntries;parentRecords+=b->records();
    auto added=phaseCache.emplace(std::move(key),std::move(e));
    if(!added.second)throw std::logic_error("duplicate phase key");
    return replayPhase(added.first->second,anchor,base);
  }
  void phaseSave(){
    save();std::cout<<"{\"type\":\"phase-codec\",\"parent_keys\":"<<phaseCache.size()
             <<",\"parent_records\":"<<parentRecords<<",\"replay_records\":"<<replayRecords
             <<",\"cache_bytes\":"<<packedUsed<<"}"<<std::endl;
  }
  void solvePhase(size_t wanted,std::string res,size_t budget){
    if(!fusedWidth||packedWidth<=fusedWidth||!packedCap)
      throw std::runtime_error("phase requires positive fused/packed widths and disk budget");
    if(!initialize(wanted))return;
    if(!res.empty())resume(res);
    else{logical=s.p.ev.size();if(!upper(convert(s.p),s.p,0,t))return;t=plus(t,s.p.len);}
    if(s.q->ev.empty()){std::cout<<"{\"type\":\"silent-anchor\"}"<<std::endl;return;}
    BP root=convert(*s.q);stages.resize(split);initPacked();fusedBudget=budget;
    madvise(packedMap,packedCap,MADV_NORMAL);
    begin=std::chrono::steady_clock::now();uint64_t start=periods;phaseSave();
    while(periods-start<additional&&eventIndex<target&&scans<maxScans&&
      std::chrono::steady_clock::now()-begin<std::chrono::seconds(seconds)){
      if(packedWidth<tail.size()){
        if(!phasePeriod(root,*s.q,t))return;
      }else if(fusedWidth<tail.size()){
        if(!upper(fusedAnchor(root),*s.q,fusedWidth,t))return;
      }else if(!upper(root,*s.q,0,t))return;
      logical+=s.q->ev.size();t=plus(t,s.q->len);++periods;
      if((periods-start)%128==0)phaseSave();
    }
    phaseSave();
  }
  void phaseSelftest(){
    uint64_t seed=0x5a4f3093d126de87ULL;
    auto r=[&](){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;};
    uint64_t cases=0,records=0,compact=0,full=0;
    for(unsigned test=0;test<1202;++test){
      Word w;I at=0;size_t n=test<130?test:1+r()%1200;
      if(test%97==0)n=10000;
      bool wide=test%11==0;
      if(test>=1200)n=200;
      for(size_t j=0;j<n;++j){
        at=plus(at,1+r()%13);
        I mass=wide?I((U(1)<<106)+r()%10000):I(4+r()%3000);
        // Keep the canonical lower envelope fixed at 2 in the targeted
        // tests (mass 4); the last odd-base phase coalesces rank 5.
        if(test>=1200)mass=(test==1201&&j+1==n)?5:4;
        w.ev.push_back({at,minus(mass,6),0});
      }
      w.len=at+1+r()%5;w.tail=r()%300;
      BP b=convert(w);auto l=g16phase::layout(b->records(),b->mass);
      std::vector<unsigned char> data(l.bytes);
      auto m=g16phase::encode(l,data.data(),b->records(),b->mass,b->tail,
        [&](size_t i){return b->u[i];},[&](size_t i){return b->rank[i];});
      if(l.compact)++compact;else ++full;
      for(unsigned j=0;j<12;++j){
        I x=j<6?I(2+j):j<9?I(2+r()%1000000):I((U(1)<<120)+r());
        std::vector<I> xs{x};uint64_t start=work;
        Word expect=run(w,xs,w.ev.size(),start);
        size_t k=0;I end=0,pending=0;
        bool ok=g16phase::replay(m,data.data(),x,end,pending,
          [&](I u,uint32_t rank){
            if(k>=expect.ev.size()||rank>=w.ev.size())throw std::logic_error("phase test extra event");
            const auto& e=expect.ev[k++];
            if(w.ev[rank].at!=e.at||u!=plus(plus(e.k,e.add),6))
              throw std::logic_error("phase test event mismatch");
            return true;
          });
        if(!ok||k!=expect.ev.size()||end!=xs[0]||pending!=expect.tail)
          throw std::logic_error("phase test end mismatch");
        ++cases;records+=k;
      }
    }
    std::cout<<"phase selftest passed: "<<cases<<" independent timed responses, "
             <<records<<" active records, "<<compact<<" compact and "<<full
             <<" full-width parent blocks"<<std::endl;
  }
};
int main(int argc,char**argv){
 try {
  PhaseHierarchy g;g.cap=8000000;g.maxWork=12000000000ULL;
  if(argc>1&&std::string(argv[1])=="--selftest"){g.selftest();g.phaseSelftest();return 0;}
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
  if(argc>14&&std::string(argv[14])!="phase")throw std::runtime_error("phase codec required");
  if(!depth||!g.split||!budget)throw std::runtime_error("zero argument");
  g.solvePhase(depth,resume,budget);
 }catch(const std::exception&e){std::cerr<<"STOP: "<<e.what()<<"\n";return 2;}
}
