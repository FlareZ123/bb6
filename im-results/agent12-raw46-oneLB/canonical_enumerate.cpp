// Reuse the shared classifier; prune only successor labels not yet canonical.
#define main sharedEnumeratorMain
#include "../agent2-tnf-raw99/enumerate.cpp"
#undef main
void canonicalBuild(Table p,int cut){
 int holes=count(p.begin(),p.end(),-1);Res a=classify(p);
 if(a.typ==0){stats["open"]++;string s=show(p);op<<s<<'\n';tree<<"[\"open\",\""<<s<<"\"]";return;}
 if(a.typ==2){stats["cycle"]++;tree<<"[\"cycle\","<<a.e<<','<<a.k<<','<<(a.dir?"true":"false")<<','<<a.b<<']';return;}
 if(holes==1){stats["last"]++;tree<<"[\"last\","<<a.n<<','<<a.s<<']';return;}
 stats["split"]++;tree<<"[\"split\","<<a.n<<','<<a.s<<",[";
 for(int i=0;i<24;i++){if(i)tree<<',';if(i%6>cut){tree<<"null";continue;}p[a.s]=i;canonicalBuild(p,cut+(i%6==cut));}tree<<"]]";
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 for(int i=0;i<W;i++){if(i)below[i]=below[i-1];below[i].set(i);}
 for(int i=W-1;i>=0;i--){if(i<W-1)above[i]=above[i+1];above[i].set(i);}
 tree.open("tree.json");op.open("open.txt");canonicalBuild(parse(argv[1]),stoi(argv[2]));tree<<'\n';
 for(auto [s,n]:stats)cout<<s<<":"<<n<<' ';cout<<'\n';
}
