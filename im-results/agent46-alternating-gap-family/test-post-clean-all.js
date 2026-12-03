"use strict";
const assert=require("node:assert/strict");
const {sectionRLE}=require("./section-rle.js");
const {plain}=require("./section-affine.js");
const {section1LC}=require("./section-1LC.js");
const {sectionDefect}=require("./section-defect.js");
const {cleanRuns,oddPrefixBorrow}=require("./borrowed-counters.js");
const {extendedPostClean:postClean}=require("./post-clean-all.js");
const step=(f,G)=>f==="1LC"?section1LC(G):["0LC","0LE"].includes(f)?sectionDefect(f,G):plain(f,G,sectionRLE);
const p5=k=>5n**BigInt(k);
let checks=0;
for(let k=2;k<=17;k++)for(const f of ["0RA","1RA","1LA","1LB","0RE","0RB","1LC","0LC","0LE"])
 for(const a of [0n,1n,100n])for(const b of [1n,2n,6n]){
  const xs=[6n*p5(k-1)-3n,...Array.from({length:k-1},(_,i)=>9n*p5(k-i-2)+a+(i===0?(k%2?2n:f==="0LC"?3n:f==="1LC"?2n:1n):0n)),b];
  const z=postClean(f,xs);let G=cleanRuns(xs),cost=0n,n=0n,gates={},stats={calls:0,budget:100000,depth:0,wraps:0,wrapped:0n,countdowns:0};
  for(let e=0;e<z.even;e++){
   const r=oddPrefixBorrow(f,G,z.n-n,step,stats);assert.equal(r.stop,"even");
   const q=step(f,r.G);G=q.G;cost+=r.cost+q.cost;n+=r.r+1n;
   for(const g of [r.gates,q.gates||{}])for(const [s,v]of Object.entries(g))gates[s]=(gates[s]||0n)+v;
  }
  assert.deepEqual(G,z.G);assert.equal(n,z.n);assert.equal(cost,z.cost);assert.deepEqual(gates,z.gates);checks++;
 }
console.log({checks});
