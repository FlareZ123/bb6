#include "far_lib.hpp"
int main(int argc,char**argv){if(argc!=3)return 2;ifstream in(argv[1]);string s;int c,h;while(in>>s>>c>>h){auto p=parse(s);auto a=scanner.run(p,atoi(argv[2]));cout<<s<<' '<<c<<' '<<h<<' '<<a.typ<<' '<<a.n<<' '<<a.s<<' '<<a.e<<' '<<a.k<<' '<<a.dir<<' '<<a.b<<endl;}}
