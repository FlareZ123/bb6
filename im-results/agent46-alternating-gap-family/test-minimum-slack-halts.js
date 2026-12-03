"use strict";
const assert=require("node:assert/strict");
const {minimumSlackHalt}=require("./minimum-slack-halts.js");
const {cleanRuns,oddPrefixBorrow}=require("./borrowed-counters.js");
const lc=require("./section-1LC.js"),df=require("./section-defect.js");
const step=(f,G)=>f==="1LC"?lc.section1LC(G):df.sectionDefect(f,G);
const str=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
let tests=0;
for(let k=2;k<=6;k++){
 let p=5n**BigInt(k-1),qs=[0n,1n,p/2n,p-4n,p-3n,p-2n,p-1n].filter(x=>x>=0n&&x<p);
 for(let z of [0n,2n,7n]){
  let tail=Array.from({length:k},(_,i)=>i===k-1?1n+(i===1?0n:z):9n*5n**BigInt(k-i-2)+(i>=2?z:0n));
  let cases=qs.map(q=>["1LC",9n*q+5n,0n]);
  cases.push(["0LC",9n*p-4n,0n],["0LC",9n*p-13n,0n],["0LC",9n*p-9n,0n],["0LC",9n*p-4n,2n]);
  for(let [f,m,s] of cases){
   let xs=[m,...tail];xs[1]+=s;let q=minimumSlackHalt(f,xs);if(!q)continue;
   let stats={calls:0,budget:10000,depth:0,wraps:0,wrapped:0n,countdowns:0},v=oddPrefixBorrow(f,cleanRuns(xs),10n**20n,step,stats);
   assert.equal(v.stop,"halt");
   let w=step(f,v.G),gates={...v.gates};for(let [t,n] of Object.entries(w.gates))gates[t]=(gates[t]||0n)+n;
   assert.equal(v.r,q.N);assert.equal(v.cost+w.cost,q.C);assert.deepEqual(v.G,q.G);assert.deepEqual(gates,q.gates);
   tests++;
  }
 }
}
console.log({tests});
