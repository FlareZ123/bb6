// Reusable exploration stages; all output remains untrusted.
#define main recipe_main
#include "search.cpp"
#undef main
int main(int argc,char**argv){
 if(argc!=6)return 2;string stage=argv[1];ifstream in(argv[2]);ofstream out(argv[3]),un(argv[4]);int cap=stoi(argv[5]);string t,lp,rp;
 while(in>>t>>lp>>rp){
  bool found=false;auto attempt=[&](Spec l,Spec r,string a,string b){if(found)return;Learn c(t,l,r,cap);if(c.check()){out<<t<<' '<<a<<'/'<<b<<' ';c.dump(out);out.flush();cerr<<"hit "<<t<<' '<<a<<'/'<<b<<' '<<c.todo.size()<<'\n';found=true;}};
  if(stage=="motif"){
   for(int n=9;n<=36&&!found;n++)for(int k=2;k<=min(n,12)&&!found;k++){attempt(Spec(n),Spec(k),"G"+to_string(n),"G"+to_string(k));attempt(Spec(k),Spec(n),"G"+to_string(k),"G"+to_string(n));}
   for(int k:{12,16,20,24,28,32,40})for(int c:{1,2,3,4})for(int m:{1,2,3,4}){if(found)break;string a=to_string(k)+":"+lp+":"+to_string(c)+":"+to_string(m),b=to_string(k)+":"+rp+":"+to_string(c)+":"+to_string(m);attempt(recipe(a),recipe(b),a,b);}
  }else if(stage=="counts"){
   for(int k=1;k<=12&&!found;k++)for(int c=1;c<=8&&!found;c++)for(int tag=0;tag<=3&&!found;tag++){
    string s="C"+to_string(k)+":"+to_string(c)+":"+to_string(tag);Spec a(k,c,tag,true);attempt(a,a,s,s);for(int j=1;j<=8&&!found;j++){string g="G"+to_string(j);attempt(a,Spec(j),s,g);attempt(Spec(j),a,g,s);}
   }
  }else if(stage=="phasegram"){
   for(int p:{4,2,3,5,6})for(int g:{2,3})for(int k=2;k<=10&&!found;k++){if((1<<g)-1>64/p||((1<<g)-1)*p+k>=64||k<g)continue;string s="W"+to_string(k)+":"+to_string(p)+":"+to_string(g);Spec a(k,p,g,0L);attempt(a,a,s,s);for(int j=1;j<=5&&!found;j++){string v="G"+to_string(j);attempt(a,Spec(j),s,v);attempt(Spec(j),a,v,s);}}
  }else return 3;
  if(!found){un<<t<<' '<<lp<<' '<<rp<<'\n';un.flush();cerr<<"miss "<<t<<'\n';}
 }
}
