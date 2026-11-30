// Active-only G16 event stream with delta-varint period storage.
#include <boost/multiprecision/cpp_int.hpp>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <memory>
#include <map>
#include <vector>
#include <optional>
using N=boost::multiprecision::cpp_int;
struct Event { N time,carry,mass; bool phase0; };
class Stream {
public:
    N mass=0;
    virtual std::optional<Event> next()=0;
    virtual ~Stream()=default;
};
class Base : public Stream {
    N t=-1;
public:
    std::optional<Event> next() override { return Event{++t,2,0,true}; }
};
static void put(std::vector<uint8_t>& v,N n) {
    assert(n>=0);
    while(n>=128){v.push_back(static_cast<uint8_t>((n&127).convert_to<unsigned>())|128);n>>=7;}
    v.push_back(n.convert_to<uint8_t>());
}
static N get(const std::vector<uint8_t>& v,size_t& p) {
    N n=0;unsigned s=0;
    while(true){uint8_t b=v.at(p++);n|=N(b&127)<<s;if(!(b&128))return n;s+=7;}
}
class Level : public Stream {
    struct Mark {size_t byte;N t,m,last_t,last_m;};
    std::unique_ptr<Stream> source;
    N a,input_mass,last_t=-1,last_m=0;
    std::map<N,Mark> seen;
    std::vector<uint8_t> hist;
    bool recording=false,cyclic=false;
    size_t start=0,pos=0;
    N first_dt,first_dm;
public:
    Level(std::unique_ptr<Stream> src,N x):source(std::move(src)),a(x),input_mass(source->mass){}
    std::optional<Event> next() override {
        while(!cyclic){
            auto ev=source->next();
            if(!ev){source.reset();seen.clear();hist.clear();cyclic=true;return {};}
            N b=ev->mass-input_mass;assert(b>=0);
            if(ev->phase0){
                recording=true;
                auto [it,ins]=seen.try_emplace(a,Mark{hist.size(),ev->time,mass,last_t,last_m});
                if(!ins){
                    const Mark& old=it->second;
                    cyclic=true;start=pos=old.byte;
                    if(pos==hist.size()){hist.clear();start=pos=0;}
                    else {
                        size_t probe=pos;
                        N dt=get(hist,probe),dm=get(hist,probe);
                        first_dt=old.last_t+dt+(ev->time-old.t)-last_t;
                        first_dm=old.last_m+dm+(mass-old.m)-last_m;
                        assert(first_dt>0 && first_dm>=0);
                    }
                    source.reset();seen.clear();break;
                }
            }
            input_mass=ev->mass;
            N r=a+b+ev->carry;
            if((r&1)!=0){a=(r+9)>>1;mass+=(r+3)>>1;continue;}
            a=(r>>1)+2;N c=(r>>1)-2;assert(c>=0);
            if(recording){put(hist,ev->time-last_t);put(hist,mass-last_m);put(hist,c);}
            last_t=ev->time;last_m=mass;
            return Event{last_t,c,mass,false};
        }
        if(hist.empty())return {};
        bool p0=pos==start;
        N dt=get(hist,pos),dm=get(hist,pos),c=get(hist,pos);
        if(p0){dt=first_dt;dm=first_dm;}
        last_t+=dt;last_m+=dm;mass=last_m;
        if(pos==hist.size())pos=start;
        return Event{last_t,c,mass,p0};
    }
};
int main(int argc,char**argv){
    int limit=argc>1?std::stoi(argv[1]):44;
    std::unique_ptr<Stream> src=std::make_unique<Level>(std::make_unique<Base>(),9);
    N a=10;size_t depth=2;
    for(int k=0;k<limit;++k){
        N before=src->mass;
        auto ev=src->next();if(!ev){std::cout<<"trap "<<k<<'\n';return 0;}
        N P=a+(ev->mass-before)+ev->carry+2,u=P+2;
        std::cout<<k+1<<' '<<ev->time<<' '<<P<<' '<<depth<<std::endl;
        if((u&(u-1))==0){std::cout<<"hit "<<k+1<<'\n';return 0;}
        std::vector<N> digits;
        while((P&1)==0){digits.push_back((P>>1)+1);P=(P>>1)-1;}
        digits.push_back(((P+1)>>1)+3);digits.push_back((P+1)>>1);
        for(size_t i=0;i+1<digits.size();++i)src=std::make_unique<Level>(std::move(src),digits[i]);
        a=digits.back();depth+=digits.size()-1;
    }
    std::cout<<"limit "<<limit<<'\n';
}
