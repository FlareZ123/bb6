"use strict";
// First-copy and cut-safe languages for separated dirty halt markers.
// All counts are automata certificates, not samples of root executions.
const R=require("./inverse-exact-range.js"),S=require("./odd-rank.js"),E=require("./odd-rank-extended.js");
const P=[2,0,3,3,3,3,4,3],B=[2,0,...Array(19).fill(3)];
const variants=S.variants.concat(E.variants);
const all=K=>({tr:[Array(K).fill(0)],acc:[true]});
function build(f,K=6,mark=false,first=false){
 const ext=E.variants.includes(f),Q=[],M=new Map(),T=[],Ends=[];
 const id=x=>{const k=JSON.stringify(x);if(!M.has(k)){M.set(k,Q.length);Q.push(x)}return M.get(k)};
 const init=[id(ext?[["A",1],0]:0),id(ext?[["A",1],1]:1)];
 const cp=s=>ext?s[0][0]==="copy":s===12;
 function act(s,g){if(ext)return E.action(f,s,g);const z=S.action(f,s,g);return z?[z]:[]}
 for(let i=0;i<Q.length;i++){
  const s=Q[i],c=cp(s);Ends.push(c?[[]]:[]);
  T.push(Array.from({length:K},(_,g)=>{
   if(first&&c)return [];
   const out=new Map();
   for(let x=g;x<=(K===6&&g===5?13:g);x++)for(const [u,w]of act(s,x)){
    if(K===5&&w.some(v=>v<0||v>=K))throw Error("alphabet overflow");
    const z=[id(u),w.map(v=>Math.min(v,K-1)+(mark&&c?K:0))];out.set(JSON.stringify(z),z);
   }
   return [...out.values()];
  }));
 }
 return {init,T,E:Ends};
}
function run(D,w,q=0){for(const g of w)q=D.tr[q][g];return q}
function live(D){
 const a=D.acc.slice(),rev=D.tr.map(()=>[]),q=[];
 for(let i=0;i<a.length;i++){if(a[i])q.push(i);for(const j of D.tr[i])rev[j].push(i)}
 for(let i=0;i<q.length;i++)for(const j of rev[q[i]])if(!a[j]){a[j]=true;q.push(j)}
 return a;
}
function quotient(D,w,exist=false){
 const L=exist?live(D):D.acc;
 return R.minimize({tr:D.tr,acc:D.tr.map((_,q)=>L[run(D,w,q)])});
}
function singleton(w,K){const D=R.prefix(w,K);D.tr[w.length]=Array(K).fill(w.length+1);return D}
function birth(f,K=6,X=all(K),P0=P){
 let U=null;
 for(let j=1;j<=3;j++){
  const D=R.image(build(f,K,false,true),quotient(X,P0.slice(j),true));
  const H=quotient(D,P0.slice(0,j));U=U?R.union(U,H):H;
 }
 return R.union(U,singleton([],K));
}
function pre(A,D,odd,cap=200000){
 const K=A.T[0].length,n=D.tr.length,Q=[],M=new Map(),tr=[],acc=[],co=live(D);
 const id=s=>{const a=[...s].filter(x=>co[x%n]).sort((a,b)=>a-b),k=a.join(",");if(!M.has(k)){M.set(k,Q.length);Q.push(a)}return M.get(k)};
 id(new Set([A.init[+odd]*n+run(D,odd?[]:[2,0])]));
 for(let i=0;i<Q.length;i++){
  const s=Q[i];acc.push(s.some(x=>A.E[Math.floor(x/n)].length&&D.acc[x%n]));
  tr.push(Array.from({length:K},(_,g)=>{const ns=new Set();for(const x of s)for(const [u,w]of A.T[Math.floor(x/n)][g])ns.add(u*n+run(D,w,x%n));return id(ns)}));
  if(Q.length>cap)throw Error("preimage cap, not a proof");
 }
 return R.minimize({tr,acc});
}
function target(j,odd,K=6,clean=true,B0=B){
 const lead=odd?[]:[2,0],w=lead.concat(B0.map((g,i)=>g+(i>=j?K:0))),D=R.prefix(w,2*K),q=lead.length;
 D.tr[q][3]=q;if(clean)D.tr[q][4]=q;
 // The target ends exactly at the boundary before P; this is not physical EOF.
 D.tr[w.length]=Array(2*K).fill(w.length+1);
 return D;
}
function shortest(D){
 const K=D.tr[0].length,q=[0],seen=new Set(q),words=[[]];
 for(let i=0;i<q.length;i++){const a=q[i];if(D.acc[a])return words[i];for(let g=0;g<K;g++){const b=D.tr[a][g];if(!seen.has(b)){seen.add(b);q.push(b);words.push(words[i].concat(g))}}}
 return null;
}
function norm(D){
 const K=D.tr[0].length,ss=new Set();let q=0;
 while(!ss.has(q)){ss.add(q);q=D.tr[q][3]}
 const Q=[],M=new Map(),tr=[],acc=[];
 const id=s=>{const a=[...s].sort((a,b)=>a-b),k=a.join(",");if(!M.has(k)){M.set(k,Q.length);Q.push(a)}return M.get(k)};
 id(ss);
 for(let i=0;i<Q.length;i++){const s=Q[i];acc.push(s.some(q=>D.acc[q]));tr.push(Array.from({length:K},(_,g)=>id(new Set(s.map(q=>D.tr[q][g])))))}
 const N={tr:[Array.from({length:K},(_,g)=>g===3?2:1),Array(K).fill(1),Array(K).fill(2)],acc:[true,true,false]};
 return R.inter(R.minimize({tr,acc}),N);
}
function oddOnly(A){
 return {init:[A.T.length,A.init[1]],T:A.T.concat([Array.from({length:A.T[0].length},()=>[])]),E:A.E.concat([[]])};
}
function age(f,d=0,max=12){
 const K=d?5:6,X=d?R.range(R.build(f),d):all(K),A=oddOnly(build(f,K)),M=build(f,K,true),V0=birth(f,K,X);
 const Allowed=norm(quotient(X,P,true));
 let V=R.inter(norm(V0),Allowed);
 const D=[1,2,3].map(j=>pre(M,target(j,false,K),false)),U=D.reduce(R.union),log=[];
 for(let i=0;i<=max;i++){
  const w=shortest(R.inter(U,V));log.push({i,states:V.tr.length,w});
  if(w!==null)return {f,d,K,birth:V0.tr.length,allowed:Allowed.tr.length,firstAbstractHit:i,log};
  const W=R.union(V,R.inter(norm(R.image(A,V,200000)),Allowed));
  if(JSON.stringify(V)===JSON.stringify(W))return {f,d,K,birth:V0.tr.length,allowed:Allowed.tr.length,fixed:true,log};
  V=W;
 }
 return {f,d,K,birth:V0.tr.length,allowed:Allowed.tr.length,log};
}
function immediate(f){
 const K=6,V=birth(f,K),A=build(f,K,true);
 const row={f,birth:V.tr.length};
 for(const odd of [false,true])row[odd?"odd":"even"]=[1,2,3].map(j=>shortest(R.inter(V,pre(A,target(j,odd,K),odd))));
 return row;
}
// Independent streaming form of the weighted grammar in CleanMarkerBirth.md.
// 'p' is the unpaired token. Only 11 and 12 are allowed complete pairs.
function gram(f,odd){return {q:"A",p:+odd,j:0}}
function gramStep(f,s,g){
 if(!s||s.j)return null;
 let {q,p}=s;
 function feed(t){for(const x of t){if(p===0)p=x;else if(p===1)p=0;else return false}return true}
 const go=(q,t=[])=>feed(t)?{q,p,j:0}:null;
 const end=(j,t,b)=>feed(t)&&p===b?{q:"end",p:0,j}:null;
 if(q==="A"){
  if(g===3)return go("A",[1,1]);
  if(g===2)return go("2");
  if(g===1)return go("F");
  if(g===4)return end(2,[1,1],1);
  return null;
 }
 if(q==="2"){
  if(g===1)return go("2",[1]);
  if(g===2)return go("A",[1,1,1]);
  if(g===0)return go("20",[1,2]);
  if(g===3)return end(2,[1,1,1],1);
  return null;
 }
 if(q==="20"){
  if(g===0)return go("A");
  if(g===4)return end(3,[],2);
  return null;
 }
 if(q==="F"){
  if((f==="0RE"||f==="1LB")&&g===3)return end(1,[1],1);
  if(f==="0RB"&&g===1)return end(1,[],1);
  if(f==="1RA"&&g===4)return end(3,[1],1);
  if(f==="1LA"&&g===2)return end(2,[1,1],1);
  if(f==="1LA"&&g===1)return go("A",[1,1]);
 }
 return null;
}
function mon(p,w){
 for(const g of w){
  if(p===0)p=g===3||g===4?0:g===2?1:4;
  else if(p===1)p=g===0?2:4;
  else if(p===2)p=g===3?3:4;
  else p=4;
 }
 return p;
}
function checkGrammar(f,odd){
 const Q=[],M=new Set(),id=s=>{const k=JSON.stringify(s);if(!M.has(k)){M.add(k);Q.push(s)}};
 id([+odd,0,gram(f,odd)]);let edges=0;
 for(let i=0;i<Q.length;i++){
  const [t,m,s]=Q[i],actual=t===12&&m>=1&&m<=3?m:0,want=s?.j||0;
  if(actual!==want)throw Error("grammar mismatch "+JSON.stringify({f,odd,t,m,s}));
  for(let g=0;g<=13;g++){
   const z=t<0||t===12?null:S.action(f,t,g);
   const v=z?mon(m,z[1]):4;
   const a=z&&v!==4?z[0]:-1,b=z&&v!==4?v:4;
   id([a,b,gramStep(f,s,g)]);edges++;
  }
 }
 return {f,odd,states:Q.length,edges};
}
function check(){
 const grammar=S.variants.flatMap(f=>[false,true].map(o=>checkGrammar(f,o)));
 const now=variants.map(immediate),ages=variants.map(f=>age(f));
 const constrained=[30,60].map(d=>age("0RE",d,13));
 const expected={"0RA":10,"0RE":10,"1LB":10,"0RB":2,"1LA":1,"1RA":0,"1LC":0,"0LC":0,"0LE":0};
 for(const a of ages)if(a.firstAbstractHit!==expected[a.f])throw Error("age regression "+JSON.stringify(a));
 for(const a of constrained)if(a.firstAbstractHit!==11)throw Error("constrained age regression");
 return {grammar,immediate:now,ages,constrained};
}
if(require.main===module)console.log(JSON.stringify(check(),null,2));
module.exports={P,B,build,birth,pre,target,norm,oddOnly,age,immediate,checkGrammar,check,quotient,shortest};
