"use strict";
// Exact first-event composition using maximum (not endpoint) signed credit.
// See GeneralCreditLift.md. No extrapolation or numeric bounds on counters.
const D=require("./mixed-dirty-clock.js"),N=require("./nested-odd.js"),B=require("./borrowed-counters.js");
const T=require("./credit-trace.js");
const countdown=["20","202","201","200"];
const oddCount=z=>z.n-BigInt(z.kind==="even");
const factor=z=>z.kind==="even"?10n:4n;
const evenPrefix=Q=>N.join(D.lit("20"),Q);
function shiftEven(G,k){return evenPrefix(B.shiftLead(G.slice(2),k))}
function virtualCount(tag,x){if(!D.tags.includes(tag)||x<0n)throw Error("tag");return x-D.offset[tag]}
// Rephase an exact finite A(M,U) summary. For countdowns M>=1 guarantees
// the first three ordinary countdown returns; a 21 prestep requires x>=1.
function rephase(tag,x,z){
 const m=virtualCount(tag,x);if(m<0n)throw Error("negative virtual count");
 const r=oddCount(z),k=factor(z),d=BigInt(Math.max(0,countdown.indexOf(tag)));
 if(tag==="20")return z;
 if(tag==="4"||tag==="21"){
  const H=tag==="4"?1n:2n,c=tag==="4"?21n:35n;
  return {...z,n:z.n+1n,cost:z.cost+c+H*(10n*r+k),
   G:z.kind==="even"?shiftEven(z.G,H):null,
   peak:z.peak+3n-H,lastLeading:z.lastLeading+H,terminalCost:z.terminalCost+k*H,...(z.trace?{trace:T.rephase(z.trace,tag,x,m)}:{})};
 }
 if(m<1n||r<d)throw Error("missing countdown prefix");
 const cost0=35n*d+5n*d*(d-1n);
 return {...z,n:z.n-d,cost:z.cost-cost0-d*(10n*(r-d)+k),
  G:z.kind==="even"?shiftEven(z.G,-d):null,
  peak:z.peak-2n*d,lastLeading:z.lastLeading-d,terminalCost:z.terminalCost-k*d,...(z.trace?{trace:T.rephase(z.trace,tag,x,m)}:{})};
}
// Child must be normalized (no initial 3s), and z must summarize its
// exact first finite event. Peak is max(3j+1-ell_j), including j=0,r.
function liftFinite(tag,x,z){
 const M=virtualCount(tag,x);if(M<z.peak)return null;
 const r=oddCount(z),C=z.cost-z.terminalCost,e=z.terminalCost;
 const r0=5n*r+3n,ell0=6n*r+3n;
 const C0=C+r*(10n*M+434n)+135n*r*(r-1n)+135n;
 const E0=z.kind==="even"?e+30n*r+10n*M+36n:e+12n*r+4n*M+17n;
 const G=z.kind==="even"?evenPrefix(N.join([[3,ell0],[4,1n]],B.shiftLead(z.G.slice(2),M-3n*r-1n))):null;
 const v={kind:z.kind,G,n:r0+BigInt(z.kind==="even"),cost:C0+E0,gates:z.gates,
  peak:9n*r+7n,lastLeading:ell0,terminalCost:E0,...(z.trace?{trace:T.wrap(z.trace,M,0n,r0)}:{})};
 return rephase(tag,x,v);
}
function fundedSummary(u,record=false){return {kind:"even",G:evenPrefix(u.Q),n:u.r+1n,cost:u.C+u.e,gates:{},peak:u.D,lastLeading:u.ell,terminalCost:u.e,...(record?{trace:T.funded(u)}:{})}}
// Exact domain: any funded mixed suffix (depth>=2 for a collision),
// one arbitrary underfunded wrapper, and arbitrary further wrappers
// satisfying the actual peak-credit condition. Return null if outside.
function solveStack(f,types,counts,step,record=false){
 if(types.length!==counts.length)throw Error("shape");
 let u=D.base,z=fundedSummary(u,record),collision=null;
 for(let i=types.length-1;i>=0;i--){
  const tag=types[i],x=counts[i],M=virtualCount(tag,x);
  if(u!==null&&M>=u.D){u=D.make(tag,x,u);z=fundedSummary(u,record);continue}
  if(u!==null&&u.depth>=2&&M>=0n){
   z=rephase(tag,x,D.firstEvent(f,M,u,step,record));collision=i;u=null;continue;
  }
  if(u===null){z=liftFinite(tag,x,z);if(z!==null)continue}
  return null;
 }
 return {...z,collision};
}
module.exports={oddCount,virtualCount,rephase,liftFinite,fundedSummary,solveStack};
