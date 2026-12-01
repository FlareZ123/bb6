// Untrusted generator of balanced, separately kernel-checkable Lean segments.
// No actual tape heights are materialized at shard boundaries.
#define main affine_split_cli
#include "root_affine_split.cpp"
#undef main
#include <filesystem>
#include <fstream>
#include <vector>

namespace fs=std::filesystem;
static std::string hexnat(const mpz_class& x){return "0x"+x.get_str(16);}
static std::string dec128(u128 x){
    std::string s; do{s.push_back(char('0'+x%10)); x/=10;}while(x);
    std::reverse(s.begin(),s.end()); return s;
}
struct Node {u64 id; Aff a;};
struct Writer {
    fs::path out;
    u64 chunk,shard,next=0;
    std::vector<std::string> modules;
    std::ofstream topbody;
    Writer(fs::path p,u64 c,u64 s):out(std::move(p)),chunk(c),shard(s) {
        fs::create_directories(out);
        topbody.open(out/"top.body");
        if(!topbody) throw std::runtime_error("cannot open top body");
    }
    static void header(std::ostream& os){
        os<<"set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
          <<"set_option exponentiation.threshold 8000000\n"
          <<"namespace BB6.Agent10.AffineSplit.Generated\n";
    }
    static void footer(std::ostream& os){
        os<<"end BB6.Agent10.AffineSplit.Generated\n";
    }
    static void emit(std::ostream& os,u64 id,u64 k,const mpz_class& low,u64 bits,
                     u128 lo,u128 hi,u64 n,const Aff& a,const State& s,
                     bool leaf,u64 left=0,u64 right=0){
        os<<"def s"<<id<<" : Segment := ⟨"<<k<<","<<hexnat(low)<<","<<bits<<","
          <<dec128(lo)<<","<<dec128(hi)<<","<<n<<",⟨"
          <<hexnat(a.p)<<","<<hexnat(a.b)<<","<<hexnat(a.c)<<","
          <<a.h<<","<<a.k0<<","<<a.k1<<"⟩,"
          <<dec128(s.lo)<<","<<dec128(s.hi)<<"⟩\n";
        os<<"theorem c"<<id<<" : Segment.Good 60 s"<<id<<" := ";
        if(leaf) os<<"shard_cert 60 64 s"<<id<<" (by decide +kernel)\n";
        else os<<"merge_cert 60 s"<<left<<" s"<<right<<" s"<<id
               <<" c"<<left<<" c"<<right<<" (by decide +kernel)\n";
        if(!os)throw std::runtime_error("output write failed");
    }
    Node walk(const mpz_class& low,u64 bits,u64 n,State& s,std::ostream* dst=nullptr){
        if(!dst && n<=shard){
            std::string name="AffineGeneratedShard"+std::to_string(modules.size());
            modules.push_back(name);
            std::ofstream os(out/(name+".lean"));
            if(!os)throw std::runtime_error("cannot open shard");
            os<<"import AffineSharded\n";header(os);
            auto ans=walk(low,bits,n,s,&os);
            footer(os);
            return ans;
        }
        auto& os=dst?*dst:topbody;
        auto k=s.k; auto lo=s.lo,hi=s.hi;
        if(n<=chunk){
            Aff a=advance(low,bits,n,s);
            auto id=next++;
            emit(os,id,k,low,bits,lo,hi,n,a,s,true);
            return {id,std::move(a)};
        }
        u64 nl=n/2,nr=n-nl,bl=std::min(bits,cap(nl));
        auto l=walk(trunc(low,bl),bl,nl,s,dst);
        if(l.a.h>=bits)throw std::runtime_error("left consumed precision");
        u64 br=std::min(bits-l.a.h,cap(nr)),need=l.a.h+br;
        mpz_class mid=l.a.p*trunc(low,need)+l.a.b;
        if(l.a.k0+4<need)mid+=trunc(l.a.c,need-l.a.k0-4)<<(l.a.k0+4);
        if(!mpz_divisible_2exp_p(mid.get_mpz_t(),l.a.h))
            throw std::runtime_error("midpoint not integral");
        mpz_fdiv_q_2exp(mid.get_mpz_t(),mid.get_mpz_t(),l.a.h);
        mpz_fdiv_r_2exp(mid.get_mpz_t(),mid.get_mpz_t(),br);
        auto r=walk(mid,br,nr,s,dst);
        auto a=join(std::move(l.a),std::move(r.a));
        auto id=next++;
        emit(os,id,k,low,bits,lo,hi,n,a,s,false,l.id,r.id);
        return {id,std::move(a)};
    }
    void finish(const Node& root,const State& s,u64 n){
        topbody.close();
        std::ofstream top(out/"AffineGeneratedRoot.lean");
        for(const auto& m:modules)top<<"import "<<m<<"\n";
        top<<"import AffineSharded\n";header(top);
        std::ifstream body(out/"top.body");
        if(fs::file_size(out/"top.body"))top<<body.rdbuf();
        top<<"theorem sharded_root_cutoff_cert (j : Nat) (hj : j<"<<s.k<<") :\n"
           <<"  ¬ CascadeSweep.ReachC (2,0) (4*2^j-j-4,0) :=\n"
           <<"  root_shard_cutoff s"<<root.id<<" c"<<root.id
           <<" (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j hj\n"
           <<"#print axioms sharded_root_cutoff_cert\n";
        footer(top);
        if(!top)throw std::runtime_error("root output failed");
        std::ofstream ml(out/"modules.txt");
        for(const auto& m:modules)ml<<m<<"\n";
        ml<<"AffineGeneratedRoot\n";
        std::ofstream meta(out/"manifest.txt");
        meta<<"steps="<<n<<"\nlevel="<<s.k<<"\nmodules="<<modules.size()+1
            <<"\nnodes="<<next<<"\nchunk="<<chunk<<"\nshard="<<shard
            <<"\nroot_id="<<root.id<<"\n";
        std::cout<<"generated steps="<<n<<" level="<<s.k<<" modules="<<modules.size()+1
                 <<" nodes="<<next<<" chunk="<<chunk<<" shard="<<shard<<"\n";
        fs::remove(out/"top.body");
    }
};
int main(int argc,char** argv){
    try{
        if(argc!=5)throw std::runtime_error("usage: generate_affine_sharded STEPS CHUNK SHARD OUTPUT");
        u64 n=std::stoull(argv[1]),c=std::stoull(argv[2]),b=std::stoull(argv[3]);
        if(!n||n>10000000||!c||c>8192||b<c||b>65536)
            throw std::runtime_error("invalid step/chunk/shard bounds");
        Writer w(argv[4],c,b);
        State s;
        auto root=w.walk(mpz_class(9),cap(n),n,s);
        if(s.steps!=n||root.a.k0!=0||root.a.k1!=s.k)
            throw std::runtime_error("root summary mismatch");
        mpz_class x=root.a.p*9+root.a.b+(root.a.c<<4);
        if(!mpz_divisible_2exp_p(x.get_mpz_t(),root.a.h))
            throw std::runtime_error("non-integral root");
        mpz_fdiv_q_2exp(x.get_mpz_t(),x.get_mpz_t(),root.a.h);
        if(level(x)!=s.k||x==gate(s.k))
            throw std::runtime_error("root level/terminal mismatch");
        w.finish(root,s,n);
        return 0;
    }catch(const std::exception& e){std::cerr<<"STOP: "<<e.what()<<"\n";return 1;}
}
