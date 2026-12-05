"use strict";
// Exclude two separated 20 tags followed by a low-credit 4, strictly
// after the initial even 20. No counter/depth bound in the terminal language.
const R=require("./inverse-exact-range.js"),I=require("./inverse-even.js"),
 L=require("./terminal-lc.js"),S=require("./terminal-safety.js");
const K=6,variants=["0RA","1RA","0RE","1LB","0RB","1LA","0LC","1LC","0LE"];
function target(max=8){
 const N=L.nfa(),s=N.state(),p=N.state(),a=N.state(),e=N.state(true);let b=N.state();
 N.edge(s,"20",p);
 for(let g=0;g<K;g++){N.edge(p,String(g),p);N.edge(e,String(g),e)}
 N.edge(p,"20",a);N.edge(a,"3",a);N.edge(a,"20",b);
 for(let i=0;i<=max;i++){N.edge(b,"4",e);const c=N.state();N.edge(b,"3",c);b=c}
 return L.det(N);
}
function strip(D){
 let s=[],p=0;while(!s.includes(p)){s.push(p);p=D.tr[p][3]}
 let Q=[],M=new Map(),d={tr:[],acc:[]};
 function id(a,start=false){a=[...new Set(a)].sort((a,b)=>a-b);let k=+start+":"+a.join();if(!M.has(k)){M.set(k,Q.length);Q.push([a,start])}return M.get(k)}
 id(s,true);
 for(let i=0;i<Q.length;i++){
  const [a,start]=Q[i];d.acc.push(a.some(q=>D.acc[q]));
  d.tr.push(Array.from({length:K},(_,g)=>id(start&&g===3?[]:a.map(q=>D.tr[q][g]))))
 }
 return R.minimize(d)
}
function imageP(A,D,odd){
 const n=A.T.length,init=A.init.slice();init[odd?0:1]=n;
 return R.image({...A,init,T:A.T.concat([Array.from({length:K},()=>[])]),E:A.E.concat([[]])},D,100000)
}
function families(){
 const F=S.families.map(([p,t])=>[p+(t==="W1"?"201":""),t==="T"?false:null,t==="T"?"plus":"any"]);
 for(let y=0;y<=5;y++)F.push(["1"+"3".repeat(y),false,"plus"]);
 for(let y=2;y<=4;y++)F.push(["2001"+"3".repeat(y),false,"plus"]);
 for(const r of [1,2])for(let s=0;s<4;s++)for(const v of [false,true])for(const t of ["zero","plus"])
  F.push(["1"+"3".repeat(2*r+s)+(r===1?"201":"202"),v,t]);
 for(const p of ["203202","20201","203201","20200"])for(const v of [false,true])for(const t of ["zero","plus"])F.push([p,v,t]);
 return F
}
function certify(){
 const T=target(),out=[],F=families();
 const sample=(a,b)=>[2,0,3,4,2,0,...Array(a).fill(3),2,0,...Array(b).fill(3),4,2];
 for(let a=0;a<20;a++)for(let b=0;b<12;b++)if(R.accepts(T,sample(a,b))!==(b<=8))throw Error("target");
 if(R.accepts(T,[2,0,...Array(19).fill(3),2,0,3,3,3,3,4,3]))throw Error("base is not the lifted target");
 for(const f of variants){
  const A=I.build(f);let D=F.map(x=>L.language(...x)).reduce(R.union),rounds=0,sizes=[],seen=new Map(),cycle=null;
  for(;!R.empty(D);rounds++){
   const k=JSON.stringify(D);
   if(seen.has(k)){cycle={start:seen.get(k),period:rounds-seen.get(k)};break}
   if(rounds>=80)throw Error("unclosed terminal language "+f);
   seen.set(k,rounds);sizes.push(D.tr.length);
   if(!R.empty(R.inter(imageP(A,D,false),T)))throw Error("terminal counterexample "+f+" "+rounds);
   D=strip(imageP(A,D,true))
  }
  out.push({f,rounds,empty:R.empty(D),cycle,sizes})
 }
 return {targetStates:T.tr.length,templateCount:F.length,variants:out}
}
module.exports={target,strip,imageP,families,certify};
if(require.main===module)console.log(JSON.stringify(certify(),null,2));
