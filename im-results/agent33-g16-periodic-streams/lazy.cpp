// Exact G16 natural-number stream acceleration. Fixed 127-bit checked integers.
// Linux: g++ -O3 -std=c++20 lazy.cpp -o lazy; ./lazy 60
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>
#include <sys/resource.h>
using U=__uint128_t;
constexpr U TAG=U(1)<<127, MAX=TAG-1;
U add(U a,U b){if(a>MAX-b)throw std::overflow_error("127-bit bound");return a+b;}
std::string str(U x){if(!x)return "0";std::string s;while(x){s.push_back('0'+x%10);x/=10;}std::reverse(s.begin(),s.end());return s;}
struct E{U t,vk;bool active()const{return vk&TAG;} U value()const{return vk&MAX;}};
struct Period{
    U boundary,period;
    std::vector<E> events;
    size_t i=0,actives=0;
    Period(U b,U p,std::vector<E>&&es):boundary(b),period(p),events(std::move(es)){
        if(!p)throw std::logic_error("zero period");
        U prev=0;for(auto&e:events){if(e.t<=prev||e.t>p)throw std::logic_error("bad period");prev=e.t;actives+=e.active();}
    }
    std::optional<E> next(){if(events.empty())return{};E e=events[i++];e.t=add(boundary,e.t);if(i==events.size()){i=0;boundary=add(boundary,period);}return e;}
};
struct Seen{U x,b;size_t i;};
struct Level{
    std::unique_ptr<Level> lower;
    std::unique_ptr<Period> periodic;
    U birth=0,x=0;
    unsigned depth=0;
    std::vector<Seen> seen;
    std::vector<E> buffer;
    uint64_t processed=0;
    static std::unique_ptr<Level> base(){auto s=std::make_unique<Level>();s->depth=~0u;s->periodic=std::make_unique<Period>(0,1,std::vector<E>{{1,TAG|4}});return s;}
    Level()=default;
    Level(std::unique_ptr<Level> lo,U b,U init):lower(std::move(lo)),birth(b),x(init),depth(lower->depth+1){}
    std::optional<E> next(){
        if(periodic)return periodic->next();
        for(;;){
            auto*p=lower->periodic.get();
            if(p){
                if(!p->actives){periodic=std::make_unique<Period>(p->boundary,p->period,std::vector<E>{});lower.reset();std::vector<E>().swap(buffer);seen.clear();return{};}
                if(!p->i){
                    U b=p->boundary;
                    auto it=std::find_if(seen.begin(),seen.end(),[&](const Seen&s){return s.x==x;});
                    if(it!=seen.end()){
                        U old=it->b;if(b<=old)throw std::logic_error("duplicate boundary");
                        auto n=buffer.size()-it->i;
                        if(it->i)buffer.erase(buffer.begin(),buffer.begin()+it->i);
                        for(auto&e:buffer)e.t-=old;
                        periodic=std::make_unique<Period>(b,b-old,std::move(buffer));
                        std::cerr<<"CYCLE "<<depth<<" birth "<<str(birth)<<" start "<<str(old)<<" period "<<str(b-old)<<" events "<<n<<" active "<<periodic->actives<<" processed "<<processed<<'\n';
                        lower.reset();seen.clear();return periodic->next();
                    }
                    seen.push_back({x,b,buffer.size()});
                }
            }
            auto in=lower->next();if(!in){periodic=std::make_unique<Period>(birth,1,std::vector<E>{});lower.reset();std::vector<E>().swap(buffer);seen.clear();return{};}
            if(in->t<=birth)throw std::logic_error("before birth");++processed;
            if(!in->active()){x=add(x,in->value());continue;}
            U r=add(x,in->value());r=r>=2?r-2:0;
            E o{in->t,0};
            if(r%2==0){x=add(r/2,2);o.vk=TAG|(r/2);}else{x=add(r/2,5);o.vk=add(r/2,2);}
            if(!seen.empty())buffer.push_back(o);
            return o;
        }
    }
};
int main(int argc,char**argv){
    unsigned limit=argc>1?std::stoul(argv[1]):43;
    auto start=std::chrono::steady_clock::now();
    auto s=std::make_unique<Level>(Level::base(),0,9);U top=10,t=0;unsigned m=2;
    try{
        for(unsigned j=1;j<=limit;j++){
            U P=0;for(;;){auto e=s->next();if(!e){std::cout<<"TRAP "<<j<<' '<<str(t)<<' '<<m<<std::endl;return 0;}if(e->t<=t)throw std::logic_error("time reversal");if(e->active()){t=e->t;P=add(top,e->value());break;}top=add(top,e->value());}
            U q=add(P,2),odd=q;unsigned k=0;while(!(odd%2)){odd/=2;k++;}
            std::cout<<j<<' '<<str(t)<<' '<<m<<' '<<str(P)<<' '<<k<<' '<<str(odd)<<std::endl;
            struct rusage ru{};getrusage(RUSAGE_SELF,&ru);std::cerr<<"TOP "<<j<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<" rss "<<ru.ru_maxrss<<'\n';
            if(odd==1){std::cout<<"HALT "<<str(t)<<' '<<str(P)<<std::endl;return 0;}if(j==limit)return 0;
            for(unsigned i=0;i<k;i++){s=std::make_unique<Level>(std::move(s),t,add(P/2,1));P=P/2-1;}
            top=add(P/2,1);s=std::make_unique<Level>(std::move(s),t,add(top,3));m+=k+1;
        }
    }catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 1;}
}
