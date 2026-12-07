
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#include <initializer_list>
using namespace std;
extern "C" {
using P=void*;
P Z3_mk_config(); void Z3_del_config(P); void Z3_set_param_value(P,const char*,const char*);
P Z3_mk_context(P); void Z3_del_context(P);
P Z3_mk_string_symbol(P,const char*); P Z3_mk_int_symbol(P,int);
P Z3_mk_bool_sort(P); P Z3_mk_const(P,P,P); P Z3_mk_not(P,P);
P Z3_mk_or(P,unsigned,P const*);
P Z3_mk_solver_for_logic(P,P); void Z3_solver_inc_ref(P,P); void Z3_solver_dec_ref(P,P);
void Z3_solver_assert(P,P,P); int Z3_solver_check(P,P); const char* Z3_solver_get_reason_unknown(P,P);
P Z3_mk_params(P); void Z3_params_inc_ref(P,P); void Z3_params_dec_ref(P,P);
void Z3_params_set_uint(P,P,P,unsigned); void Z3_solver_set_params(P,P,P);
P Z3_solver_get_model(P,P); void Z3_model_inc_ref(P,P); void Z3_model_dec_ref(P,P);
bool Z3_model_eval(P,P,P,bool,P*); int Z3_get_bool_value(P,P);
}
struct SAT{
 P ctx,sol,bs; vector<P> pos{nullptr},neg{nullptr}; long long clauses=0;
 SAT(unsigned ms){P cfg=Z3_mk_config();ctx=Z3_mk_context(cfg);Z3_del_config(cfg);sol=Z3_mk_solver_for_logic(ctx,Z3_mk_string_symbol(ctx,"QF_FD"));Z3_solver_inc_ref(ctx,sol);bs=Z3_mk_bool_sort(ctx);P p=Z3_mk_params(ctx);Z3_params_inc_ref(ctx,p);Z3_params_set_uint(ctx,p,Z3_mk_string_symbol(ctx,"timeout"),ms);Z3_solver_set_params(ctx,sol,p);Z3_params_dec_ref(ctx,p);}
 int var(){int i=pos.size();P p=Z3_mk_const(ctx,Z3_mk_int_symbol(ctx,i),bs);pos.push_back(p);neg.push_back(Z3_mk_not(ctx,p));return i;}
 void add(vector<int>const&a){vector<P> v;v.reserve(a.size());for(int x:a){assert(x);v.push_back(x>0?pos[x]:neg[-x]);}P z=v.size()==1?v[0]:Z3_mk_or(ctx,v.size(),v.data());Z3_solver_assert(ctx,sol,z);++clauses;}
 void add(initializer_list<int>a){P buf[8];assert(a.size()<=8);unsigned n=0;for(int x:a){assert(x);buf[n++]=x>0?pos[x]:neg[-x];}Z3_solver_assert(ctx,sol,n==1?buf[0]:Z3_mk_or(ctx,n,buf));++clauses;}
 void exactly(vector<int>const&a){add(a);for(unsigned i=0;i<a.size();++i)for(unsigned j=0;j<i;++j)add({-a[i],-a[j]});}
 bool value(P m,int i){P a=nullptr;assert(Z3_model_eval(ctx,m,pos[i],true,&a));return Z3_get_bool_value(ctx,a)==1;}
 ~SAT(){Z3_solver_dec_ref(ctx,sol);Z3_del_context(ctx);}
};
using W=vector<int>;using Mat=vector<vector<int>>;
struct Problem{
 SAT s;int k,M;map<W,Mat> mats;vector<Mat>Pgood;W B,A;
 Problem(int k,int M,unsigned ms):s(ms),k(k),M(M){}
 Mat mat(bool unique=false){Mat m(k,W(k));for(auto&row:m){for(int&v:row)v=s.var();if(unique)s.exactly(row);}return m;}
 Mat& get(W w){auto it=mats.find(w);if(it!=mats.end())return it->second;Mat m=mat(true);
  if(w.empty()){for(int i=0;i<k;++i)s.add({m[i][i]});}
  else if(w.size()>1){W tail(w.begin()+1,w.end());auto &U=get(tail),&V=get(W{w[0]});
   for(int i=0;i<k;++i)for(int j=0;j<k;++j)for(int t=0;t<k;++t)s.add({-U[i][j],-V[j][t],m[i][t]});
  }
  return mats.emplace(move(w),move(m)).first->second;
 }
 static pair<W,int> emit(int a,bool g){W o;int p=0;for(int i=0;i<a;++i){if(g^((a-i-1)&1))++p;else{o.push_back(p);p=0;}}return {o,p};}
 static W blank(int a){auto[o,p]=emit(a,true);o.push_back(p);o.push_back(3);return o;}
 static W turn1(int a,int b){auto[o,p]=emit(a,false);o.push_back(p+3);o.push_back(b-2);return o;}
 static W turn2(int a,int c){auto[o,p]=emit(a,true);o.push_back(p);o.push_back(1);o.push_back(c);return o;}
 void base(W u,W v,bool all){assert(!v.empty());int f=v[0];auto&U=get(u);auto&V=get(W(v.begin()+1,v.end()));for(int q=0;q<(all?k:1);++q)for(int i=0;i<k;++i)for(int j=0;j<k;++j)s.add({-U[q][i],-V[q][j],Pgood[f][i][j]});}
 void stop(W u){auto&U=get(u);for(int q=0;q<k;++q)for(int i=0;i<k;++i)s.add({-U[q][i],B[i]});}
 void build(bool sym){
  for(int x=0;x<=M;++x)get(W{x});
  for(int x=0;x<=M;++x)Pgood.push_back(mat());B.resize(k);A.resize(k);for(int i=0;i<k;++i){B[i]=s.var();A[i]=s.var();s.add({-B[i],-A[i]});}
  auto&seed=get(W{3});for(int i=0;i<k;++i)s.add({-seed[0][i],A[i]});
  base({}, {0,3},false);
  for(int a=0;a<=M;++a){
   base({a},blank(a),false);base({a,0},blank(a),false);base({a,0,0},blank(a),false);
   base({a,0,0,0},blank(a),true);
   for(int b=2;b<=M;++b)base({a,b},turn1(a,b),true);
   for(int c=1;c<=M;++c){base({a,0,c},turn2(a,c),true);stop({a,0,0,c});}
  }
  // Aggregate overflow antecedents so the same implication is not duplicated
  // over every scanned input symbol and every tail state.
  W overflow(k);for(int i=0;i<k;++i){overflow[i]=s.var();for(int f=0;f<=M;++f)if(f+3>M)for(int j=0;j<k;++j)s.add({-Pgood[f][i][j],overflow[i]});}
  for(int a=0;a<=M;++a){
   auto&U=get({a,1});
   for(int i=0;i<k;++i)for(int x=0;x<k;++x){s.add({-B[i],-U[i][x],B[x]});s.add({-overflow[i],-U[i][x],B[x]});}
   auto[o,p]=emit(a,false);assert(p==0);
   for(int f=0;f+3<=M;++f){
    W v=o;v.push_back(f+3);int F=v[0];W rest(v.begin()+1,v.end());
    if(rest.empty()){for(int i=0;i<k;++i)for(int j=0;j<k;++j)for(int x=0;x<k;++x)s.add({-Pgood[f][i][j],-U[i][x],Pgood[F][x][j]});}
    else{auto&V=get(rest);auto R=mat();for(int i=0;i<k;++i)for(int j=0;j<k;++j)for(int x=0;x<k;++x)s.add({-Pgood[f][i][j],-U[i][x],R[x][j]});for(int x=0;x<k;++x)for(int j=0;j<k;++j)for(int y=0;y<k;++y)s.add({-R[x][j],-V[j][y],Pgood[F][x][y]});}
   }
  }
  for(int f=0;f<=M;++f){auto&T=get(W{f});for(int i=0;i<k;++i)for(int j=0;j<k;++j)for(int x=0;x<k;++x)s.add({-Pgood[f][i][j],-A[i],-T[j][x],A[x]});}
  if(sym){vector<W> es;for(int i=0;i<k;++i)for(int x=0;x<=M;++x)es.push_back(get(W{x})[i]);
   for(int j=1;j<k;++j){W at;for(int e=0;e<(M+1)*j;++e)at.push_back(es[e][j]);s.add(at);if(j>1)for(int e=0;e<(M+1)*j;++e){W cl={-es[e][j]};for(int p=0;p<e;++p)cl.push_back(es[p][j-1]);s.add(cl);}}
  }
 }
 void solve(){cerr<<"k="<<k<<" M="<<M<<" vars="<<s.pos.size()-1<<" clauses="<<s.clauses<<endl;int res=Z3_solver_check(s.ctx,s.sol);cout<<"result "<<res<<" "<<(res==0?Z3_solver_get_reason_unknown(s.ctx,s.sol):"")<<endl;if(res!=1)return;P m=Z3_solver_get_model(s.ctx,s.sol);Z3_model_inc_ref(s.ctx,m);for(int i=0;i<k;++i){for(int x=0;x<=M;++x)for(int j=0;j<k;++j)if(s.value(m,get(W{x})[i][j]))cout<<j<<" ";cout<<s.value(m,A[i])<<"\n";}Z3_model_dec_ref(s.ctx,m);}
};
int main(int argc,char**argv){int k=argc>1?atoi(argv[1]):5,M=argc>2?atoi(argv[2]):7,ms=argc>3?atoi(argv[3]):20000;Problem p(k,M,ms);p.build(argc<5||string(argv[4])!="nosym");p.solve();}
