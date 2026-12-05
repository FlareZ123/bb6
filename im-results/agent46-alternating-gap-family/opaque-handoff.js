"use strict";
// Exact handoffs for the five exposed tags, with arbitrary concrete suffix U.
const D=require("./mixed-dirty-clock.js"),N=require("./nested-odd.js"),T=require("./credit-trace.js");
const lit=D.lit,lead=n=>[[3,n]];
function drop20(G){
 let a=G.map(x=>x.slice());if(a[0]?.[0]!==2||a[0][1]!==1n||a[1]?.[0]!==0)throw Error("bad even");
 if(a[1][1]===1n)return a.slice(2);a[1][1]--;return a.slice(1)
}
function transport(f,tag,n,y,U,step){
 if(n<0n||y<1n)throw Error("bad lead");
 if(tag==="132"&&f!=="1LC"||tag==="123"&&(f!=="1LC"||y!==1n))throw Error("variant-specific handoff");
 const prefixGates=tag==="132"?{3:1n}:tag==="123"?{2:1n,3:1n}:{};
 let q,expect,delta;
 if(tag==="123")return require("./token-handoff.js").transport123(n,U,step);
 {  q=step(f,U);let k=q.G===null?"halt":N.classify(q.G);
  if(k==="halt"){expect=null;delta=4n*(n+y)+({"212":12n,"2112":16n,"200":9n,"132":11n})[tag]}
  else{
   let Q=k==="even"?drop20(q.G):q.G;
   if(tag==="212"){expect=N.join(k==="even"?lit("20"):[],lead(n+y+2n),Q);delta=10n*(n+y)+24n}
   else if(tag==="2112"){expect=N.join(k==="odd"?lit("20"):[],lead(n+y+(k==="even"?3n:2n)),Q);delta=10n*(n+y)+(k==="even"?22n:40n)}
   else if(tag==="200"){expect=k==="even"?N.join(lit("20"),lead(n),lit("4"),lead(y),Q):N.join(lead(n+1n),lit("21"),lead(y-1n),Q);delta=10n*(n+y)+(k==="even"?16n:24n)}
   else if(tag==="132"){expect=k==="even"?N.join(lit("20"),lead(n+1n),lit("21"),lead(y),Q):N.join(lead(n+1n),lit("4"),lead(y),Q);delta=10n*(n+y)+(k==="even"?32n:24n)}
   else throw Error("unknown handoff");
  }
 }
 return {G:expect,cost:q.cost+delta,gates:T.gatesAdd(prefixGates,T.gatesOf(q))}
}
module.exports={transport,drop20};
