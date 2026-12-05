"use strict";
const D=require("./mixed-dirty-clock.js"),P=require("./general-credit-lift.js"),T=require("./credit-trace.js"),B=require("./borrowed-counters.js"),N=require("./nested-odd.js"),{step}=require("./test-mixed-dirty-clock.js");
function direct(f,G){
 const states=[{G,cost:0n,gates:{}}],ds=[1n-B.leading3(G)];let i=0;
 for(;i<30000;i++){
  const q=step(f,G);if(N.classify(q.G)!=="odd")break;
  G=q.G;states.push({G,cost:states[i].cost+BigInt(q.cost),gates:T.gatesAdd(states[i].gates,T.gatesOf(q))});
  ds.push(3n*BigInt(i+1)+1n-B.leading3(G));
 }
 if(i===30000)throw Error("direct cap");
 return {states,ds};
}
function check(){
 let seed=413;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 let profiles=0,points=0,ranges=0,crossings=0,outer=0,huge=0,largest=0n;
 function compare(f,G,z){
  const q=direct(f,G),tr=z.trace;
  if(tr.r!==BigInt(q.states.length-1))throw Error("length mismatch");
  let peak=null;
  for(let i=0;i<q.states.length;i++){
   const j=BigInt(i),p=tr.at(j);if(!D.eq(p,q.states[i]))throw Error(D.ser({f,G,j,p,want:q.states[i]}));
   peak=peak===null||q.ds[i]>peak?q.ds[i]:peak;
   if(tr.peakAt(j)!==peak)throw Error("peak mismatch");points++;
  }
  if(peak!==z.peak)throw Error("summary peak mismatch");
  for(let j=0;j<15;j++){
   const a=rand(q.states.length),b=a+rand(q.states.length-a),p=q.ds.slice(a,b+1).reduce((x,y)=>x>y?x:y);
   if(tr.rangePeak(BigInt(a),BigInt(b))!==p)throw Error("range mismatch");ranges++;
   const M=BigInt(rand(Number(peak)+3)),cross=q.ds.findIndex(x=>x>M);
   if(tr.cross(M)!==(cross===-1?null:BigInt(cross)))throw Error("cross mismatch");
   const k=M===0n?0n:cross<0?tr.r:BigInt(cross)-(q.ds[cross]===M+1n?0n:1n);
   if(T.legalBlocks(tr,M)!==k)throw Error("legal prefix mismatch");crossings++;
  }
 }
 for(let i=0;i<300;i++){
  const dep=2+rand(2),ts=Array.from({length:dep},()=>D.tags[rand(6)]),ss=Array.from({length:dep},()=>BigInt(rand(6))),V=D.withSlacks(ts,ss),m=BigInt(rand(Number(V.D)+3)),f=D.variants[rand(9)];
  let z=D.firstEvent(f,m,V,step,true);compare(f,D.word("20",m,V.G),z);profiles++;
  const tag=D.tags[rand(6)],x=m+D.offset[tag];if(x<0n)continue;
  z=P.rephase(tag,x,z);let G=D.word(tag,x,V.G);compare(f,G,z);outer++;
  const t=D.tags[rand(6)],y=z.peak+D.offset[t]+BigInt(rand(4));
  z=P.liftFinite(t,y,z);G=D.word(t,y,G);compare(f,G,z);outer++;
 }
 for(const f of D.variants){
  const V=D.withSlacks(Array.from({length:40},(_,i)=>D.tags[i%6]),Array(40).fill(10n**70n));
  const z=D.firstEvent(f,V.D/2n,V,step,true),tr=z.trace;
  const j=tr.r/2n,cp=tr.cross(tr.peakAt(j)-1n);
  if(cp===null||cp>j||tr.deficit(cp)<=tr.peakAt(j)-1n||cp>0n&&tr.peakAt(cp-1n)>tr.peakAt(j)-1n)throw Error("large cross");
  if(tr.at(tr.r).cost!==z.cost-z.terminalCost||tr.peakAt(tr.r)!==z.peak)throw Error("large summary");
  if(tr.r>largest)largest=tr.r;huge++;
 }
 return {profiles,points,ranges,crossings,outer,huge,largest};
}
if(require.main===module)console.log(D.ser(check()));
module.exports={check};
