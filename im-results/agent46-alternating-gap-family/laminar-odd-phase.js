"use strict";
// Exact symbolic guard partition on normalized odd phases.
// Shape -1 = 3^(threshold+x), -2 = gap 13+x, x natural.
const sym=require("./symbolic-gap-transducer.js");
const threshold=f=>["1LC","0LC","0LE"].includes(f)?3:2;
function atomize(f,S){let n=0,T=[];for(let a of S){if(a===-1){for(let j=2;j<threshold(f);j++)T.push(3);T.push({kind:"run",id:n++})}else if(a===-2)T.push({kind:"high",id:n++});else T.push(a)}return T}
function options(e,t,kind){
 const {c,vars}=e,out=[];
 for(let n=Math.max(0,c);n<t;n++)if(vars.length||c===n)out.push({atoms:kind==="run"?Array(n).fill(3):[n],guard:{e,lo:n,hi:n},map:null});
 if(c>=t||vars.length)out.push({atoms:[kind==="run"?-1:-2],guard:{e,lo:t,hi:null},map:{c:c-t,vars}});
 return out;
}
function branches(f,S){
 const T=atomize(f,S),P=sym.symbolic(f,T),t=threshold(f);
 if(!P.length)return {kind:"halt",edges:[]};
 const p=P[0];if(!p.odd)return {kind:"even",edges:[],atoms:p.atoms};
 let segments=[],run={c:0,vars:[]};
 function flush(){if(run.c||run.vars.length)segments.push({kind:"run",e:run});run={c:0,vars:[]}}
 for(const a of p.atoms){
  if(a===3)run.c++;
  else if(typeof a!=="number"&&a.kind==="run"){run.c+=a.base;run.vars.push(a.id)}
  else{flush();if(typeof a==="number")segments.push({kind:"literal",a});else segments.push({kind:"high",e:{c:a.base,vars:[a.id]}})}
 }flush();
 const lead=segments[0]?.kind==="run"?segments.shift().e:{c:0,vars:[]};
 let paths=[{S:[],map:[],guards:[],lead}];
 for(const a of segments){
  if(a.kind==="literal"){for(const q of paths)q.S.push(a.a);continue}
  const O=options(a.e,a.kind==="run"?t:13,a.kind);
  paths=paths.flatMap(q=>O.map(o=>({S:q.S.concat(o.atoms),map:o.map?q.map.concat(o.map):q.map.slice(),guards:q.guards.concat(o.guard),lead})));
 }
 for(const p of paths){
  const seen=new Set();for(const e of [p.lead,...p.guards.map(g=>g.e)])for(const i of e.vars){if(seen.has(i))throw Error("duplicate source expression");seen.add(i)}
  if(seen.size!==T.filter(a=>typeof a!=="number").length)throw Error("lost input");
  let prev=-1;for(const e of p.map)for(const i of e.vars){if(i<=prev)throw Error("order");prev=i}
 }
 return {kind:"odd",edges:paths};
}
const add=(a,b)=>{if(a.mask&b.mask)throw Error("not copyless");return {c:a.c+b.c,mask:a.mask|b.mask}};
function pull(e,M){return e.vars.reduce((z,i)=>add(z,M[i]),{c:e.c,mask:0})}
function constrain(C,e,lo,hi){
 lo-=e.c;hi=hi===null?Infinity:hi-e.c;
 if(!e.mask)return lo<=0&&hi>=0;
 const old=C.get(e.mask)||[0,Infinity];lo=Math.max(0,lo,old[0]);hi=Math.min(hi,old[1]);
 if(lo>hi)return false;C.set(e.mask,[lo,hi]);return true
}
// Exact feasibility: sums of disjoint independent integer intervals fill their
// sum interval. The historical supports are laminar by copylessness.
function feasible(C){
 const keys=[...C.keys()].sort((a,b)=>a-b), R=new Map();
 for(let i=0;i<keys.length;i++){
  const m=keys[i];let used=0,lo=0,hi=0;
  for(let j=i-1;j>=0;j--){const a=keys[j],inter=a&m;if(!inter)continue;if(inter!==a)throw Error("non-laminar supports");if(used&a){if((used&a)!==a)throw Error("overlap");continue}used|=a;lo+=R.get(a)[0];hi+=R.get(a)[1]}
  if(used!==m)hi=Infinity;
  const [l,h]=C.get(m);lo=Math.max(lo,l);hi=Math.min(hi,h);if(lo>hi)return false;R.set(m,[lo,hi]);
 }
 return true
}
function solve(f,S,opts={}){
 const cap=opts.cap??1000000,n=S.filter(a=>a<0).length;if(n>25)throw Error("too many variables");
 const M=Array.from({length:n},(_,i)=>({c:0,mask:1<<i})),C=new Map(M.map(e=>[e.mask,[0,Infinity]]));
 if(opts.bounds)for(let i=0;i<n;i++){const [l,h]=opts.bounds[i];if(!constrain(C,M[i],l,h))throw Error("empty initial domain")}
 const out={nodes:0,rejected:0,halt:[],even:[],ray:[],cycle:[],cap:[],shapes:0,maxDepth:0},cache=new Map(),active=new Set();
 function visit(S,M,C,L,d){
  out.nodes++;out.maxDepth=Math.max(out.maxDepth,d);
  const key=S.join(","),rec=()=>({S,M,C:[...C].map(([m,[l,h]])=>[m,l,h===Infinity?null:h]),L,d});
  if(out.nodes>cap){out.cap.push(rec());return}
  if(key==="2,0"){out.ray.push(rec());return}
  if(active.has(key)){out.cycle.push(rec());return}
  if(!cache.has(key))cache.set(key,branches(f,S));
  const B=cache.get(key);
  if(B.kind!=="odd"){out[B.kind].push(rec());return}
  active.add(key);
  for(const e of B.edges){
   const D=new Map(C);let ok=true;
   for(const g of e.guards)if(!constrain(D,pull(g.e,M),g.lo,g.hi)){ok=false;break}
   if(!ok||!feasible(D)){out.rejected++;continue}
   visit(e.S,e.map.map(e=>pull(e,M)),D,add(L,pull(e.lead,M)),d+1);
  }
  active.delete(key);
 }
 visit(S,M,C,{c:0,mask:0},0);out.shapes=cache.size;return out
}
function summary(r){return Object.fromEntries(Object.entries(r).map(([k,v])=>[k,Array.isArray(v)?v.length:v]))}
function matches(C,x){return C.every(([m,l,h])=>{let s=0;for(let i=0;i<x.length;i++)if(m&(1<<i))s+=x[i];return s>=l&&(h===null||s<=h)})}
function concrete(f,S,x,cap=10000){let G=sym.expand(atomize(f,S),x,true);for(let d=0;d<=cap;d++){while(G[0]===3)G.shift();if(G.join(",")==="2,0")return {kind:"ray",d};const P=sym.direct(f,G);if(!P.length)return{kind:"halt",d};if(!P[0].odd)return{kind:"even",d};G=P[0].G}return {kind:"cap"}}
function test(){
 let seed=846;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const out=[];
 for(const f of sym.variants){for(let j=0;j<20;j++){const S=[2,0,-1];for(let i=0,n=rand(7);i<n;i++){S.push(rand(5));if(rand(3)===0&&S.at(-1)!==3)S.push(-1)}S.push(2);const n=S.filter(a=>a<0).length;
 const R=solve(f,S,{cap:10000});for(let k=0;k<8;k++){const x=Array.from({length:n},()=>rand(20)),a=concrete(f,S,x),z=[];
 for(const kind of ["halt","even","ray","cycle","cap"])for(const cell of R[kind])if(matches(cell.C,x))z.push({kind,d:cell.d});
 if(z.length!==1)throw Error("partition violation "+JSON.stringify({f,S,x,z}));
 if(!["cycle","cap"].includes(z[0].kind)&&(a.kind!==z[0].kind||a.d!==z[0].d))throw Error("concrete mismatch "+JSON.stringify({f,S,x,a,z}));
 }out.push({f,S,...summary(R)})}}
 return{checks:out.length*8,shapes:out.length}
}
module.exports={threshold,atomize,branches,solve,summary,feasible,constrain,pull,matches,concrete,test};
if(require.main===module)console.log(JSON.stringify(test(),null,2));
