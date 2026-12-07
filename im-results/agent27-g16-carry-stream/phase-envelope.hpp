// Exact shared-phase grouped-word codec. No hashes decide arithmetic equality.
#pragma once
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <stdexcept>
#include <utility>

namespace g16phase {
using I=__int128_t;
using U=__uint128_t;
inline I add(I a,I b){I c;if(__builtin_add_overflow(a,b,&c))throw std::overflow_error("phase addition");return c;}
inline I sub(I a,I b){I c;if(__builtin_sub_overflow(a,b,&c))throw std::overflow_error("phase subtraction");return c;}
inline void require(bool b,const char* s){if(!b)throw std::logic_error(s);}
constexpr size_t warm=128;
constexpr unsigned nextRank[2][6]={{0,3,1,4,2,5},{2,0,3,1,4,2}};
constexpr unsigned a3[4]={1,3,4,2};

inline void put32(unsigned char* p,uint32_t v){std::memcpy(p,&v,4);}
inline uint32_t get32(const unsigned char* p){uint32_t v;std::memcpy(&v,p,4);return v;}
inline void put64(unsigned char* p,uint64_t v){std::memcpy(p,&v,8);}
inline uint64_t get64(const unsigned char* p){uint64_t v;std::memcpy(&v,p,8);return v;}
inline void putI(unsigned char* p,I v){std::memcpy(p,&v,16);}
inline I getI(const unsigned char* p){I v;std::memcpy(&v,p,16);return v;}
// The compact representation uses unsigned 104-bit cumulative coordinates;
// no truncation is permitted. Full-width representation is always available.
inline void putE(unsigned char* p,I v,bool compact){
  require(v>=0,"negative cumulative coordinate");
  if(!compact){putI(p,v);return;}
  U w=U(v);require((w>>104)==0,"compact cumulative overflow");
  put64(p,uint64_t(w));put32(p+8,uint32_t(w>>64));p[12]=uint8_t(w>>96);
}
inline I getE(const unsigned char* p,bool compact){
  if(!compact)return getI(p);
  return I(U(get64(p))|(U(get32(p+8))<<64)|(U(p[12])<<96));
}
struct Layout {
  size_t prefix=0,n=0,words=0,stride=0,bitmap=0,bytes=0;
  bool compact=false;
};
inline Layout layout(size_t total,I mass){
  require(mass>=0,"negative parent mass");
  Layout l;l.prefix=std::min(total,warm);l.n=total-l.prefix;
  l.compact=(U(mass)>>104)==0;
  // Anchor rank is always 32 bits; B is one byte.
  l.stride=(l.compact?13:16)+4+1;
  l.words=l.n/64+(l.n%64!=0);
  U raw=U(l.prefix)*20+U(l.n)*l.stride;
  U all=raw+U(6)*l.words*8;
  require(all<=std::numeric_limits<size_t>::max(),"phase layout size overflow");
  l.bitmap=size_t(raw);l.bytes=size_t(all);return l;
}
struct Meta {
  Layout l;
  I Lprefix=2,Lend=2,sumGroups=0,inputTail=0;
  std::array<unsigned,6> endRank{0,1,2,3,4,5};
};
inline I lower(I L,I u){return sub(add(L,u),1)/2;}
inline I step(I x,I u){
  I z=add(x,u);return (z&1)?add(z,3)/2:sub(z,2)/2;
}
inline bool active(I x,I u){return !(add(x,u)&1);}

// Input accessors are only evaluated during construction. Rank refers to
// the common base anchor, never a compressed index. All six responses
// share the same cumulative mass array, rank array, and affine offset.
template<class MassAt,class RankAt>
Meta encode(Layout l,unsigned char* mem,size_t total,I mass,I inputTail,
            MassAt massAt,RankAt rankAt){
  require(total==l.prefix+l.n&&inputTail>=0,"phase encode dimensions");
  require(l.bytes==0||mem!=nullptr,"null phase buffer");
  Meta m;m.l=l;m.inputTail=inputTail;
  I L=2,S=0;uint32_t prior=0;
  for(size_t i=0;i<l.prefix;++i){
    I u=massAt(i);uint32_t rank=rankAt(i);
    require(u>=4&&(!i||rank>prior),"invalid phase prefix");
    putI(mem+i*20,u);put32(mem+i*20+16,rank);
    prior=rank;S=add(S,u);L=lower(L,u);
  }
  m.Lprefix=L;
  if(l.words)std::memset(mem+l.bitmap,0,l.words*6*8);
  std::array<unsigned,6> q{0,1,2,3,4,5};
  for(size_t i=0;i<l.n;++i){
    size_t j=l.prefix+i;I u=massAt(j);uint32_t rank=rankAt(j);
    require(u>=4&&(!j||rank>prior),"invalid phase suffix");
    prior=rank;unsigned p=unsigned(add(L,u)&1);
    L=lower(L,u);S=add(S,u);
    unsigned char* row=mem+l.prefix*20+i*l.stride;
    putE(row,sub(S,L),l.compact);
    size_t ewidth=l.compact?13:16;
    put32(row+ewidth,rank);
    for(unsigned r=0;r<6;++r){
      if(((p+q[r])&1)==0){
        auto* bit=mem+l.bitmap+(r*l.words+i/64)*8;
        put64(bit,get64(bit)|(uint64_t(1)<<(i%64)));
      }
      q[r]=nextRank[p][q[r]];
    }
    row[ewidth+4]=uint8_t(q[0]);
  }
  m.Lend=L;m.sumGroups=S;m.endRank=q;
  require(add(S,inputTail)==mass,"phase parent mass mismatch");
  return m;
}

// The callback receives exact emitted group mass and original anchor rank.
// Returns false only if the caller stops at an event; no final state is
// then asserted. Prefix handling covers arbitrary initial states >=2.
template<class Emit>
bool replay(const Meta& m,const unsigned char* mem,I initial,
            I& finalState,I& passive,Emit emit){
  require(initial>=2,"invalid phase initial state");
  const auto& l=m.l;I x=initial,pending=0,emitted=0;
  for(size_t i=0;i<l.prefix;++i){
    const auto* row=mem+i*20;I u=getI(row);bool even=active(x,u);
    I y=step(x,u);pending=add(pending,sub(add(x,u),y));x=y;
    if(even){
      require(pending>0,"nonpositive phase prefix output");
      if(!emit(pending,get32(row+16)))return false;
      emitted=add(emitted,pending);pending=0;
    }
  }
  if(l.n){
    I rr=sub(x,m.Lprefix);
    require(rr>=0&&rr<=5,"canonical phase window failure");
    unsigned r=unsigned(rr),rmod=r==5?0:r;
    size_t ewidth=l.compact?13:16;
    for(size_t w=0;w<l.words;++w){
      uint64_t mask=get64(mem+l.bitmap+(r*l.words+w)*8);
      while(mask){
        unsigned bit=unsigned(__builtin_ctzll(mask));mask&=mask-1;
        size_t i=w*64+bit;require(i<l.n,"phase bitmap range");
        const auto* row=mem+l.prefix*20+i*l.stride;
        unsigned rank=(unsigned(row[ewidth+4])+a3[(i+1)%4]*rmod)%5;
        I total=sub(add(initial,getE(row,l.compact)),I(rank));
        I u=sub(total,emitted);
        require(u>0,"nonpositive phase suffix output");
        if(!emit(u,get32(row+ewidth)))return false;
        emitted=total;
      }
    }
    x=add(m.Lend,I(m.endRank[r]));
  }
  // Trailing passive input increases the ordinary state, not the output.
  passive=sub(sub(add(initial,m.sumGroups),x),emitted);
  require(passive>=0,"negative phase passive output");
  finalState=add(x,m.inputTail);
  require(add(add(finalState,passive),emitted)==add(initial,add(m.sumGroups,m.inputTail)),
          "phase replay flux");
  return true;
}
} // namespace g16phase
