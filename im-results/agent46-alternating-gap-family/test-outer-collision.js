"use strict";
const assert=require("node:assert/strict");
const {outerCollision,variants}=require("./outer-collision.js");
const {cleanRuns}=require("./borrowed-counters.js");
const {classify}=require("./nested-odd.js");
const {plain}=require("./section-affine.js");
const {sectionRLE}=require("./section-rle.js");
const lc=require("./section-1LC.js"),df=require("./section-defect.js");
const step=(f,G)=>f==="1LC"?lc.section1LC(G):f==="0LC"||f==="0LE"?df.sectionDefect(f,G):plain(f,G,sectionRLE);
function xsFor(k,m,s){return [m,...Array.from({length:k},(_,i)=>i===k-1?1n+(k===1?s:0n):9n*5n**BigInt(k-i-2)+(i===0?s:0n))]}
function check(f,xs,through){
 const q=outerCollision(f,xs,through);assert(q);
 let G=cleanRuns(xs),C=0n,N=0n,gates=0n;
 while(N<q.n){
  const z=step(f,G);assert(z.G);
  const gs=z.gates||(z.gate!==null?{[z.gate]:1n}:{});
  for(const [t,v] of Object.entries(gs)){assert.equal(t,"3");gates+=BigInt(v)}
  C+=z.cost;N++;G=z.G;
  if(N<q.n)assert.equal(classify(G),"odd");
 }
 assert.deepEqual(G,q.G);assert.equal(C,q.cost);assert.equal(gates,q.gates[3]||0n);
 if(q.kind==="gate"){assert.equal(step(f,G).gate,3);assert.equal(gates,0n)}
 else assert.equal(classify(G),"even");
 return gates;
}
let first=0,full=0,counts={};
for(let k=1;k<=4;k++){
 let D=9n*5n**BigInt(k-1);
 let outer=k<4?Array.from({length:Number(D)+1},(_,i)=>BigInt(i)):Array.from({length:45},(_,i)=>BigInt(i)).concat(Array.from({length:45},(_,i)=>D-BigInt(i)));
 for(const m of outer)for(const s of [1n,7n]){check("0RE",xsFor(k,m,s),false);first++}
 outer=k<=2?Array.from({length:Number(D)+1},(_,i)=>BigInt(i)):Array.from({length:18},(_,i)=>BigInt(i)).concat(Array.from({length:18},(_,i)=>D-BigInt(i)));
 for(const m of outer)for(const s of [4n,11n])for(const f of variants){const g=check(f,xsFor(k,m,s),true);counts[g]=(counts[g]||0)+1;full++}
}
console.log({first,full,counts});
