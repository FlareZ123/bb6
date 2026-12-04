#!/usr/bin/env python3
"""Untrusted reproducible candidate census for C1=1RE; no proof acceptance.
Usage: python3 OneRECensus.py OUTPUT_DIR [0LA 0LB ...]
Compiler: g++ C++17. Outputs cut TSV, open tables, hard candidates, late TSV.
Existing source cut scanner and symmetric saturation are reused verbatim except
the root selection and the added asymmetric ngram parameter sweep.
"""
import pathlib, subprocess, sys
D = pathlib.Path(__file__).resolve().parent
S = D.parent / "agent32-linear-side-cycle"
out=pathlib.Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True)
branches=sys.argv[2:] or "0LA 0LB 0LD 1LA 1LB 1LD 1RD 0LF 0RF 1LF 1RF".split()
def compile_file(name, source):
    src=out/(name+".cpp");src.write_text(source)
    subprocess.run(["g++","-O3","-std=c++17","-I",str(S),str(src),"-o",str(out/name)],check=True)
    return out/name
src=(D/"discover.cpp").read_text()
src=src[:src.index("int main(")]+r'''
int main(int argc,char**argv){
 if(argc!=3)return 2;
 auto p=parse("1RB---1RC---0RD1RE1LB---------------");
 string s=argv[1];p[8]=encode(s[0],s[1],s[2]);
 int cut=max(5,p[8]%6+1);limit=500;
 string prefix=argv[2];out.open(prefix+".tsv");op.open(prefix+".open");
 build(p,cut,6,6,1);
 for(auto x:cnt)cout<<x<<" ";cout<<endl;
}
'''
disc=compile_file("onere-discover",src)
src=(D/"run_fast.cpp").read_text().replace("int push(int i,int b){int r=", "int push(int i,int b){if(p.kind==2)return ((i<<1)|b)&((1<<p.width)-1);int r=").replace("Param p,int cap):l(p),r(p)", "Param p,Param q,int cap):l(p),r(q)")
src=src[:src.index("int main(")]+r'''
int main(){
 auto ps=params();vector<pair<int,int>> ng;
 for(int l=1;l<=8;l++)for(int r=1;r<=8;r++)ng.emplace_back(l,r);
 sort(ng.begin(),ng.end(),[](auto a,auto b){return tuple(a.first+a.second,a.first)<tuple(b.first+b.second,b.first);});
 int n=0,ngn=0,rn=0,hn=0;string s;
 while(cin>>s){n++;bool solved=false;
 for(auto [l,r]:ng){Saturate a(s,{2,0,l,0,0,0},{2,0,r,0,0,0},10000);if(a.check()){ngn++;solved=true;break;}}
 if(solved)continue;
 for(auto p:ps){Saturate a(s,p,p,3000);if(a.check()){rn++;solved=true;break;}}
 if(!solved){hn++;cout<<s<<endl;}
 }
 cerr<<n<<" "<<ngn<<" "<<rn<<" "<<hn<<endl;
}
'''
sat=compile_file("onere-saturate",src)
src=(D/"discover.cpp").read_text()
src=src[:src.index("int mask(")]+r'''
int main(){string s;while(cin>>s){auto a=scanner.run(parse(s),200000);
 cout<<a.typ<<" "<<(a.typ==2?a.e+a.k:a.n)<<" "<<s;
 if(a.typ==2)cout<<" "<<a.e<<" "<<a.k<<" "<<a.dir<<" "<<a.b;
 cout<<endl;
 }}
'''
late=compile_file("onere-late",src)
for e in branches:
    prefix=out/e
    print(e,flush=True)
    subprocess.run([disc,e,str(prefix)],check=True)
    with prefix.with_suffix(".open").open() as f, prefix.with_suffix(".hard").open("w") as g:
        subprocess.run([sat],stdin=f,stdout=g,check=True)
    with prefix.with_suffix(".hard").open() as f, prefix.with_suffix(".late").open("w") as g:
        subprocess.run([late],stdin=f,stdout=g,check=True)
