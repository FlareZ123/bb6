"use strict";
const D=require("./mixed-dirty-clock.js"),N=require("./nested-odd.js"),B=require("./borrowed-counters.js"),P=require("./general-credit-lift.js"),{step}=require("./test-mixed-dirty-clock.js");
function direct(f,G,limit=200000){
 let n=0n,cost=0n,peak=1n,lastLeading=0n,gates={};
 for(let k=0;k<limit;k++){
  const q=step(f,G);cost+=BigInt(q.cost);
  for(const [i,v]of Object.entries(q.gates??{}))gates[i]=(gates[i]??0n)+BigInt(v);
  G=q.G;if(!G)return {kind:"halt",G,n,cost,gates,peak,lastLeading,terminalCost:BigInt(q.cost)};
  n++;if(N.classify(G)==="even")return {kind:"even",G,n,cost,gates,peak,lastLeading,terminalCost:BigInt(q.cost)};
  lastLeading=B.leading3(G);const d=3n*n+1n-lastLeading;if(d>peak)peak=d;
 }
 throw Error("direct cap");
}
function check(){
 let seed=173;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 let profiles=0,rephases=0,lifts=0,halts=0,nonmonotone=0,rows={},largestGap=0n,witness=null,stackChecks=0,haltLifts=0;
 function compare(f,G,a){
  const b=direct(f,G);for(const key of Object.keys(b))if(!D.eq(a[key],b[key]))throw Error(D.ser({key,f,G,a,b}));
 }
 for(let i=0;i<2400;i++){
  const depth=2+rand(2),ts=Array.from({length:depth},()=>D.tags[rand(6)]),ss=Array.from({length:depth},()=>BigInt(rand(6))),V=D.withSlacks(ts,ss),m=BigInt(rand(Number(V.D)+3)),f=D.variants[rand(9)];
  const a=D.firstEvent(f,m,V,step);compare(f,D.word("20",m,V.G),a);profiles++;halts+=+(a.kind==="halt");rows[a.row??"full"]=(rows[a.row??"full"]??0)+1;
  const gap=a.peak-(3n*P.oddCount(a)+1n-a.lastLeading);
  if(gap>0n)nonmonotone++;
  if(gap>largestGap){largestGap=gap;witness={f,m,ts,ss,peak:a.peak,endpoint:a.peak-gap};}
  if(i>=700)continue;
  const tag=D.tags[rand(6)],x=m+D.offset[tag];if(x<0n||P.virtualCount(tag,x)<0n)continue;
  const b=P.rephase(tag,x,a);let G=D.word(tag,x,V.G);compare(f,G,b);rephases++;
  let z=b,types=[tag,...ts],counts=[x,...(function(){let c=[];for(let u=V;u.depth;u=u.child)c.push(u.X);return c})()];
  for(let j=0;j<2;j++){
   const t=D.tags[rand(6)],y=z.peak+D.offset[t]+BigInt(rand(4));
   const below=z.peak+D.offset[t]-1n;
   if(below>=0n&&P.liftFinite(t,below,z)!==null)throw Error("credit guard");
   z=P.liftFinite(t,y,z);if(!z)throw Error("funded lift");
   G=D.word(t,y,G);types.unshift(t);counts.unshift(y);
   if(z.n<=20000n){compare(f,G,z);lifts++}
  }
  const whole=P.solveStack(f,types,counts,step);
  if(!whole)throw Error("stack domain");
  for(const key of ["kind","G","n","cost","gates","peak","lastLeading","terminalCost"])if(!D.eq(whole[key],z[key]))throw Error("stack seam "+key);
  stackChecks++;
 }
 const V=D.withSlacks(["4","4"],[0n,0n]);
 for(const [f,m] of [["0LC",32n],["0LC",36n],["0LC",41n],["1LC",41n]]){
  const a=D.firstEvent(f,m,V,step);if(a.kind!=="halt")throw Error("expected LC halt");
  for(const tag of D.tags){
   const x=m+D.offset[tag],b=P.rephase(tag,x,a),G=D.word(tag,x,V.G);
   compare(f,G,b);
   for(const t of D.tags){
    const y=b.peak+D.offset[t],z=P.liftFinite(t,y,b);
    compare(f,D.word(t,y,G),z);haltLifts++;
   }
  }
 }
 for(const f of D.variants)for(const slack of [0n,1n,5n,10n**80n]){
  const U=D.withSlacks(["4","4"],[slack,0n]),z=D.firstEvent(f,4n,U,step);
  if(z.kind!=="even"||P.oddCount(z)!==17n||z.peak!==25n||3n*P.oddCount(z)+1n-z.lastLeading!==23n-slack)throw Error("unbounded peak family "+D.ser(z));
 }
 return {profiles,rephases,lifts,halts,nonmonotone,rows,largestGap,witness,stackChecks,haltLifts,unboundedPeakTests:36};
}
if(require.main===module)console.log(D.ser(check()));
module.exports={direct,check};
