// High-only certificate generator, using the existing exact low-bit simulator
// solely to discover untrusted valuation/increment tokens.
#define main affine_split_cli
#include "root_affine_split.cpp"
#undef main
#include <filesystem>
#include <fstream>
#include <vector>

namespace fs=std::filesystem;
constexpr u128 S64=u128(1)<<64;
static std::vector<uint16_t> tokens;
static void capture(unsigned a,unsigned d){
    if(a>=256||d>=256)throw std::runtime_error("token out of range");
    tokens.push_back(uint16_t(a|(d<<8)));
}
static std::string hexnat(const mpz_class& x){return "0x"+x.get_str(16);}
static std::string dec128(u128 x){
    std::string s;do{s.push_back(char('0'+x%10));x/=10;}while(x);
    std::reverse(s.begin(),s.end());return s;
}
static std::pair<u128,u128> correction64(u64 k,u64 c){
    if(k>=128)return {0,1};
    u128 x=u128(2*k+c)*S64;
    return {x>>k,ceil_shift(x,unsigned(k))};
}
struct HighState{u64 k=0;u128 lo=9*S64,hi=9*S64;};
static bool safe(const HighState& s){
    return 8*S64<s.lo+correction64(s.k,3).first &&
           s.hi+correction64(s.k,5).second<16*S64;
}
static Aff token_step(u64 i,HighState& s){
    if(!safe(s))throw std::runtime_error("high-only interval ambiguous at token "+std::to_string(i));
    unsigned a=tokens[i]&255,d=tokens[i]>>8;
    unsigned h=a+1,shift=h+d;
    if(a>MAX_A||shift>=128)throw std::runtime_error("token arithmetic guard");
    u128 p=pow3u(a);auto [cl,ch]=correction64(s.k,5);
    u128 l=s.lo+16*S64+cl,u=s.hi+16*S64+ch;
    if(u>~u128(0)/p||l>~u128(0)/p)throw std::runtime_error("128-bit product overflow");
    Aff z;z.p=static_cast<unsigned long>(p);z.b=z.p*(2*s.k+5);z.c=z.p;
    z.h=h;z.k0=s.k;z.k1=s.k+d;
    s.lo=(l*p)>>shift;s.hi=ceil_shift(u*p,shift);s.k+=d;
    return z;
}
static Aff block(u64 first,u64 n,HighState& s){
    if(n==1)return token_step(first,s);
    u64 nl=n/2;
    Aff l=block(first,nl,s),r=block(first+nl,n-nl,s);
    return join(std::move(l),std::move(r));
}
struct Node{u64 id;Aff a;};
struct Writer{
    fs::path out;
    u64 chunk,shard,next=0;
    std::vector<std::string> modules;
    std::ofstream topbody;
    Writer(fs::path p,u64 c,u64 s):out(std::move(p)),chunk(c),shard(s){
        fs::create_directories(out);topbody.open(out/"top.body");
        if(!topbody)throw std::runtime_error("cannot open top body");
    }
    static void header(std::ostream& os,const std::string& ns="BB6.Agent10.AffineSplit.Generated"){
        os<<"set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
          <<"set_option exponentiation.threshold 8000000\n"
          <<"namespace "<<ns<<"\n"
          <<"open CascadePeriodic CascadePeriodic.HighSharded\n";
    }
    static void footer(std::ostream& os,const std::string& ns="BB6.Agent10.AffineSplit.Generated"){os<<"end "<<ns<<"\n";}
    static void emit(std::ostream& os,u64 id,u64 first,u64 n,const HighState& start,
                     const HighState& end,const Aff& a,bool leaf,u64 l=0,u64 r=0){
        mpz_class seamcoef=a.c<<4;
        os<<"def s"<<id<<" : Segment := ⟨⟨"<<start.k<<","<<dec128(start.lo)<<","
          <<dec128(start.hi)<<"⟩,⟨"<<end.k<<","<<dec128(end.lo)<<","
          <<dec128(end.hi)<<"⟩,⟨"<<a.h<<","<<a.k1-a.k0<<","<<hexnat(a.p)
          <<","<<hexnat(seamcoef)<<","<<hexnat(a.b)<<","<<n<<"⟩⟩\n";
        os<<"theorem c"<<id<<" : Segment.Good s"<<id<<" := ";
        if(leaf){
            mpz_class code;
            mpz_import(code.get_mpz_t(),n,-1,sizeof(uint16_t),0,0,tokens.data()+first);
            unsigned fuel=0;while((u64(1)<<fuel)<n)++fuel;
            os<<"packed_claim_cert s"<<id<<" "<<fuel<<" "<<n<<" "<<hexnat(code)
              <<" (by decide +kernel)\n";
        }else os<<"merge_claim_cert s"<<l<<" s"<<r<<" s"<<id<<" c"<<l<<" c"<<r
                 <<" (by decide +kernel)\n";
        if(!os)throw std::runtime_error("output write failed");
    }
    Node walk(u64 first,u64 n,HighState& s,std::ostream* dst=nullptr){
        if(!dst&&n<=shard){
            auto name="AffineGeneratedShard"+std::to_string(modules.size());
            modules.push_back(name);std::ofstream os(out/(name+".lean"));
            if(!os)throw std::runtime_error("cannot open shard");
            os<<"import HighSharded\n";header(os);auto node=walk(first,n,s,&os);
            footer(os);return node;
        }
        auto& os=dst?*dst:topbody;HighState start=s;
        if(n<=chunk){
            auto a=block(first,n,s);auto id=next++;
            emit(os,id,first,n,start,s,a,true);return {id,std::move(a)};
        }
        auto nl=n/2;
        auto l=walk(first,nl,s,dst);auto r=walk(first+nl,n-nl,s,dst);
        auto a=join(std::move(l.a),std::move(r.a));auto id=next++;
        emit(os,id,first,n,start,s,a,false,l.id,r.id);return {id,std::move(a)};
    }

    // Materialize only shard-boundary heights. Each shard kernel-checks its
    // own exact equation and exports a Path; the final module only joins paths.
    void finishEndpoints(u64 n,const Aff& target,const State& exact,u64 offset=0){
        const bool extension=offset!=0;
        const std::string ns=extension?"BB6.Agent10.AffineSplit.ExtensionMillion":"BB6.Agent10.AffineSplit.Generated";
        const std::string stem=extension?"AffineExtension":"AffineGenerated";
        mpz_class x=9;
        HighState s;
        if(extension){
            // Recompute untrusted numerical data only. The new Lean root
            // imports the accepted path and must unify its exact endpoint.
            auto prefix=block(0,offset,s);
            x=prefix.p*9+prefix.b+(prefix.c<<4);
            if(!mpz_divisible_2exp_p(x.get_mpz_t(),prefix.h))
                throw std::runtime_error("nonintegral extension start");
            mpz_fdiv_q_2exp(x.get_mpz_t(),x.get_mpz_t(),prefix.h);
            if(!mpz_odd_p(x.get_mpz_t())||s.k!=776018||level(x)!=s.k||!safe(s))
                throw std::runtime_error("extension start mismatch");
        }
        u64 first=offset;
        while(first<n){
            u64 count=std::min(shard,n-first),i=modules.size();
            std::string name=stem+"Shard"+std::to_string(i);
            modules.push_back(name);
            std::ofstream os(out/(name+".lean"));
            if(!os)throw std::runtime_error("cannot open endpoint shard");
            os<<"import HighSharded\n";header(os,ns);
            const auto start_k=s.k;
            const mpz_class h0=(x-5)/2;
            auto nd=walk(first,count,s,&os);
            if(nd.a.k0!=start_k||nd.a.k1!=s.k)
                throw std::runtime_error("endpoint level summary mismatch");
            mpz_class y=nd.a.p*x+nd.a.b+(nd.a.c<<(nd.a.k0+4));
            if(!mpz_divisible_2exp_p(y.get_mpz_t(),nd.a.h))
                throw std::runtime_error("nonintegral endpoint");
            mpz_fdiv_q_2exp(y.get_mpz_t(),y.get_mpz_t(),nd.a.h);
            if(y<=x||!mpz_odd_p(y.get_mpz_t())||level(y)!=s.k||y==gate(s.k))
                throw std::runtime_error("endpoint state mismatch");
            const mpz_class h1=(y-5)/2;
            os<<"def endpointStart"<<i<<" : Nat := "<<hexnat(h0)<<"\n"
              <<"def endpointFinish"<<i<<" : Nat := "<<hexnat(h1)<<"\n"
              <<"theorem endpointPath"<<i<<" : CascadeResetShield.Path CascadeResetShield.Edge "
              <<"endpointStart"<<i<<" endpointFinish"<<i<<" :=\n"
              <<"  endpoint_path_cert s"<<nd.id<<" endpointStart"<<i<<" endpointFinish"<<i
              <<" c"<<nd.id<<" (by decide +kernel)\n";
            if(first+count==n)
                os<<"theorem lastEndpointBound : CascadeResetShield.fatal "<<s.k
                  <<" < endpointFinish"<<i<<" :=\n"
                  <<"  endpoint_bound_sound endpointFinish"<<i<<" "<<s.k<<" (by decide +kernel)\n";
            footer(os,ns);
            if(!os)throw std::runtime_error("endpoint shard write failed");
            x=std::move(y);first+=count;
        }
        mpz_class reference=target.p*9+target.b+(target.c<<4);
        if(!mpz_divisible_2exp_p(reference.get_mpz_t(),target.h))
            throw std::runtime_error("reference endpoint nonintegral");
        mpz_fdiv_q_2exp(reference.get_mpz_t(),reference.get_mpz_t(),target.h);
        if(x!=reference||s.k!=exact.k||!safe(s))
            throw std::runtime_error("exact endpoint / high interval disagreement");
        topbody.close();
        std::ofstream top(out/(stem+"Root.lean"));
        if(extension)top<<"import AffineGeneratedRoot\n";
        for(const auto& m:modules)top<<"import "<<m<<"\n";
        top<<"import HighSharded\n";header(top,ns);
        // Emit opaque intermediate path theorems in a balanced tree.
        // Definitional equality of adjacent literal endpoint definitions is
        // all the kernel needs; no root summary or root congruence is present.
        auto joinPaths=[&](auto&& self,u64 l,u64 r)->std::string{
            if(r-l==1)return "endpointPath"+std::to_string(l);
            u64 mid=l+(r-l)/2;
            auto lp=self(self,l,mid),rp=self(self,mid,r);
            std::string name="stitched_"+std::to_string(l)+"_"+std::to_string(r);
            top<<"theorem "<<name<<" : CascadeResetShield.Path CascadeResetShield.Edge "
               <<"endpointStart"<<l<<" endpointFinish"<<r-1<<" :=\n"
               <<"  CascadeResetShield.path_trans "<<lp<<" "<<rp<<"\n";
            return name;
        };
        auto proof=joinPaths(joinPaths,0,modules.size());
        const auto last=modules.size()-1;
        if(extension){
            top<<"theorem suffix_root_path : CascadeResetShield.Path CascadeResetShield.Edge endpointStart0 endpointFinish"
               <<last<<" := "<<proof<<"\n"
               <<"theorem endpoint_root_path : CascadeResetShield.Path CascadeResetShield.Edge 2 endpointFinish"
               <<last<<" := CascadeResetShield.path_trans BB6.Agent10.AffineSplit.Generated.endpoint_root_path suffix_root_path\n";
        }else{
            top<<"theorem endpoint_root_path : CascadeResetShield.Path CascadeResetShield.Edge 2 endpointFinish"
               <<last<<" := "<<proof<<"\n";
        }
        top<<"theorem sharded_root_cutoff_cert (j : Nat) (hj : j≤"<<s.k<<") :\n"
           <<"  ¬ CascadeSweep.ReachC (2,0) (4*2^j-j-4,0) :=\n"
           <<"  source_fatal_exclusion_of_path endpointFinish"<<last<<" "<<s.k
           <<" endpoint_root_path lastEndpointBound j hj\n"
           <<"#print axioms sharded_root_cutoff_cert\n";
        footer(top,ns);
        if(!top)throw std::runtime_error("endpoint root output failed");
        std::ofstream ml(out/"modules.txt");
        for(const auto& m:modules)ml<<m<<"\n";
        ml<<stem<<"Root\n";
        std::ofstream meta(out/"manifest.txt");
        meta<<"mode="<<(extension?"endpoint-extension":"endpoint-stitched")<<"\n";
        if(extension)meta<<"offset="<<offset<<"\n";
        meta<<"steps="<<n<<"\nlevel="<<s.k<<"\nmodules="<<modules.size()+1
            <<"\nnodes="<<next<<"\nchunk="<<chunk<<"\nshard="<<shard<<"\n";
        fs::remove(out/"top.body");
        std::cout<<"generated endpoint-stitched steps="<<n<<" level="<<s.k
                 <<" shards="<<modules.size()<<" nodes="<<next<<"\n";
    }
    void finish(const Node& root,const HighState& s,u64 n){
        if(!safe(s))throw std::runtime_error("final high-safe guard ambiguous");
        topbody.close();std::ofstream top(out/"AffineGeneratedRoot.lean");
        for(const auto& m:modules)top<<"import "<<m<<"\n";
        top<<"import HighSharded\n";header(top);std::ifstream body(out/"top.body");
        if(fs::file_size(out/"top.body"))top<<body.rdbuf();
        top<<"theorem sharded_root_cutoff_cert (j : Nat) (hj : j≤"<<s.k<<") :\n"
           <<"  ¬ CascadeSweep.ReachC (2,0) (4*2^j-j-4,0) :=\n"
           <<"  root_high_cutoff_cert s"<<root.id<<" c"<<root.id
           <<" (by decide +kernel) (by decide +kernel) (by decide +kernel) j hj\n"
           <<"#print axioms sharded_root_cutoff_cert\n";
        footer(top);if(!top)throw std::runtime_error("root output failed");
        std::ofstream ml(out/"modules.txt");
        for(const auto& m:modules)ml<<m<<"\n";
        ml<<"AffineGeneratedRoot\n";
        std::ofstream meta(out/"manifest.txt");
        meta<<"mode=high-only\nsteps="<<n<<"\nlevel="<<s.k<<"\nmodules="<<modules.size()+1
            <<"\nnodes="<<next<<"\nchunk="<<chunk<<"\nshard="<<shard<<"\nroot_id="<<root.id<<"\n";
        std::cout<<"generated high-only steps="<<n<<" level="<<s.k<<" modules="<<modules.size()+1
                 <<" nodes="<<next<<" chunk="<<chunk<<" shard="<<shard<<"\n";
        fs::remove(out/"top.body");
    }
};
int main(int argc,char** argv){
    try{
        if(argc!=5 && ((argc!=6&&argc!=7)||std::string(argv[5])!="endpoint"))
            throw std::runtime_error("usage: generate_high_sharded STEPS CHUNK SHARD OUTPUT [endpoint [1000000]]");
        u64 n=std::stoull(argv[1]),c=std::stoull(argv[2]),b=std::stoull(argv[3]);
        if(!n||n>10000000||!c||c>8192||b<c||b>65536)throw std::runtime_error("invalid bounds");
        tokens.reserve(n);tokenObserver=capture;
        State exact;Aff target=advance(mpz_class(9),cap(n),n,exact);
        tokenObserver=nullptr;
        if(tokens.size()!=n||exact.steps!=n)throw std::runtime_error("token count mismatch");
        Writer w(argv[4],c,b);
        if(argc>=6){
            u64 offset=argc==7?std::stoull(argv[6]):0;
            if(argc==7&&(offset!=1000000||offset>=n))
                throw std::runtime_error("unsupported accepted-prefix offset");
            w.finishEndpoints(n,target,exact,offset);return 0;
        }
        HighState s;auto root=w.walk(0,n,s);
        if(root.a.p!=target.p||root.a.b!=target.b||root.a.c!=target.c||
           root.a.h!=target.h||root.a.k0!=0||root.a.k1!=s.k||s.k!=exact.k)
            throw std::runtime_error("independent high-word summary mismatch");
        mpz_class x=root.a.p*9+root.a.b+(root.a.c<<4);
        if(trunc(x,root.a.h+1)!=(mpz_class(1)<<root.a.h))
            throw std::runtime_error("root odd-integrality mismatch");
        mpz_fdiv_q_2exp(x.get_mpz_t(),x.get_mpz_t(),root.a.h);
        if(level(x)!=s.k||x==gate(s.k))throw std::runtime_error("root level/terminal mismatch");
        w.finish(root,s,n);return 0;
    }catch(const std::exception& e){std::cerr<<"STOP: "<<e.what()<<"\n";return 1;}
}
