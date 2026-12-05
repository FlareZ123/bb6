"use strict";
// Exact random-access odd traces. All times, costs, and deficits are BigInt.
const {join}=require("./nested-odd.js");
const {leading3,shiftLead}=require("./borrowed-counters.js");
const max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b;
const eq=(a,b)=>JSON.stringify(a,(_,v)=>typeof v==="bigint"?String(v):v)===JSON.stringify(b,(_,v)=>typeof v==="bigint"?String(v):v);
const lit=s=>[...s].map(x=>[Number(x),1n]);
function gatesAdd(a,b,sgn=1n){
 const out={...a};
 for(const [k,v] of Object.entries(b??{})){out[k]=(out[k]??0n)+sgn*BigInt(v);if(out[k]===0n)delete out[k];else if(out[k]<0n)throw Error("negative gate count")}
 return out;
}
function gatesOf(q){return q.gates?gatesAdd({},q.gates):q.gate===null||q.gate===undefined?{}:{[q.gate]:1n}}
function trace(r,at,rangePeak){
 const checked=t=>{if(typeof t!=="bigint"||t<0n||t>r)throw Error("trace time")};
 const T={r,at(t){checked(t);return at(t)},rangePeak(a,b){checked(a);checked(b);if(a>b)throw Error("trace range");return rangePeak(a,b)}};
 T.peakAt=t=>T.rangePeak(0n,t);
 T.deficit=t=>3n*t+1n-leading3(T.at(t).G);
 T.cross=m=>{
  if(T.peakAt(r)<=m)return null;
  if(T.deficit(0n)>m)return 0n;
  let a=0n,b=r;
  while(b-a>1n){const j=(a+b)/2n;if(T.peakAt(j)>m)b=j;else a=j}
  return b;
 };
 return T;
}
// For a deficit increasing after the first step, every interval maximum
// is attained at one of its endpoints (a possible initial downward jump).
function endpointTrace(r,at){
 const D=t=>3n*t+1n-leading3(at(t).G);
 return trace(r,at,(a,b)=>max(D(a),D(b)));
}
function point(G){return endpointTrace(0n,()=>({G,cost:0n,gates:{}}))}
function one(G,q){if(!q.G)throw Error("nonlive single");return endpointTrace(1n,t=>t===0n?{G,cost:0n,gates:{}}:{G:q.G,cost:BigInt(q.cost),gates:gatesOf(q)})}
function slice(T,a,b=T.r){
 if(a<0n||a>b||b>T.r)throw Error("bad slice");
 const p=T.at(a);
 return trace(b-a,t=>{const q=T.at(a+t);return {G:q.G,cost:q.cost-p.cost,gates:gatesAdd(q.gates,p.gates,-1n)}},
 (i,j)=>T.rangePeak(a+i,a+j)-3n*a);
}
function shift(T,H){
 if(leading3(T.at(0n).G)+H<0n)throw Error("negative initial shift");
 return trace(T.r,t=>{const p=T.at(t);return {G:shiftLead(p.G,H),cost:p.cost+10n*H*t,gates:p.gates}},(a,b)=>T.rangePeak(a,b)-H);
}
function concat(pieces){
 if(!pieces.length)throw Error("empty concatenation");
 const entries=[];let r=0n,cost=0n,gates={},prev=null;
 for(const T of pieces){
  const first=T.at(0n),last=T.at(T.r);
  if(prev!==null&&!eq(prev,first.G))throw Error("trace seam");
  entries.push({T,start:r,cost,gates});r+=T.r;cost+=last.cost;gates=gatesAdd(gates,last.gates);prev=last.G;
 }
 function locate(t){
  let a=0,b=entries.length;
  while(b-a>1){const j=(a+b)>>1;if(entries[j].start<=t)a=j;else b=j}
  return a;
 }
 return trace(r,t=>{const e=entries[locate(t)],p=e.T.at(t-e.start);return {G:p.G,cost:e.cost+p.cost,gates:gatesAdd(e.gates,p.gates)}},
 (a,b)=>{
  let ans=null;
  for(let i=locate(a);i<=locate(b);i++){
   const e=entries[i],v=3n*e.start+e.T.rangePeak(max(0n,a-e.start),min(e.T.r,b-e.start));
   ans=ans===null?v:max(ans,v);
  }
  return ans;
 });
}
function funded(u){return endpointTrace(u.r,t=>{const p=u.part(t);return {G:p.G,cost:p.cost,gates:{}}})}
// Maximum number of synchronized five-blocks legal on the supplied
// normalized child path. The endpoint may have exactly zero credit;
// every earlier state must have positive credit.
function legalBlocks(T,M){
 if(leading3(T.at(0n).G)!==0n||M<0n)throw Error("unnormalized credit query");
 if(M===0n)return 0n;
 const j=T.cross(M);
 if(j===null)return T.r;
 return T.deficit(j)===M+1n?j:j-1n;
}
// A partial virtual 20 wrapper, including up to three final countdowns.
// A prefix of 5a+d returns uses child time a+(d==4). All guards checked.
function wrap(T,M,N,r){
 if(M<0n||N<0n||r<0n||leading3(T.at(0n).G)!==0n)throw Error("wrapper domain");
 const a=r/5n,d=r%5n,k=a+BigInt(d===4n);
 if(k>T.r||k>legalBlocks(T,M))throw Error("wrapper credit failure");
 if(d>0n&&T.deficit(a)>M)throw Error("terminal countdown credit failure");
 return endpointTrace(r,t=>{
  const a=t/5n,d=t%5n,k=a+BigInt(d===4n),p=T.at(k),ell=leading3(p.G);
  const x=M-3n*a+ell-(d===4n?2n:d>0n?1n:0n),lead=N+6n*a+d;
  const tag=d===4n?"21":["20","202","201","200"][Number(d)];
  const tc=d===4n?40n*N+210n*a+10n*M+179n:d*(10n*N+60n*a+35n)+5n*d*(d-1n);
  const cost=p.cost+a*(50n*N+10n*M+254n)+135n*a*(a-1n)+tc;
  return {G:join([[3,lead]],lit(tag),[[3,x]],shiftLead(p.G,-ell)),cost,gates:p.gates};
 });
}
function drop(G,n){
 const out=[];for(const [g,k] of G){const d=min(k,n);n-=d;if(k>d)out.push([g,k-d])}
 if(n)throw Error("drop beyond word");
 return out;
}
function rephase(T,tag,x,M){
 if(tag==="20")return T;
 if(tag==="4"||tag==="21"){
  const H=tag==="4"?1n:2n,c=tag==="4"?21n:35n;
  const G=join(lit(tag),[[3,x]],drop(T.at(0n).G,2n+M)),U=shift(T,H);
  return concat([one(G,{G:U.at(0n).G,cost:c}),U]);
 }
 const d=BigInt(["20","202","201","200"].indexOf(tag));
 if(d<1n)throw Error("phase tag");
 return shift(slice(T,d),-d);
}
module.exports={trace,endpointTrace,point,one,slice,shift,concat,funded,legalBlocks,wrap,rephase,gatesAdd,gatesOf,drop};
