"use strict";
const assert=require("node:assert/strict");
const {outerCollision,variants}=require("./outer-collision.js");
const {cleanRuns,oddPrefixBorrow}=require("./borrowed-counters.js");
const {section1LC}=require("./section-1LC.js");
const {sectionDefect}=require("./section-defect.js");
const {plain}=require("./section-affine.js");
const {sectionRLE}=require("./section-rle.js");
const step=(f,G)=>f==="1LC"?section1LC(G):["0LC","0LE"].includes(f)?sectionDefect(f,G):plain(f,G,sectionRLE);
let ok=0,skip=0;
for(let k=1;k<=5;k++){
 let p=5n**BigInt(k-1);
 let ms=new Set([0n,1n,...Array.from({length:18},(_,i)=>BigInt(i)).filter(m=>m<9n*p),...Array.from({length:18},(_,i)=>9n*p-1n-BigInt(i)).filter(m=>m>=0n),...Array.from({length:9},(_,i)=>9n*(p/2n)+BigInt(i))]);
 for(let m of ms)for(let s=1n;s<=3n;s++)for(let f of variants){
  let x=[m,...Array.from({length:k},(_,i)=>(i===k-1?1n:9n*5n**BigInt(k-i-2))+(i===0?s:2n))];
  let z=outerCollision(f,x,true);if(!z){skip++;continue}
  let a=oddPrefixBorrow(f,cleanRuns(x),10n**20n,step,{calls:0,budget:100000,depth:0,wraps:0,wrapped:0n,countdowns:0}),b=step(f,a.G),g={...a.gates};
  for(let [t,n] of Object.entries(b.gates||{}))g[t]=(g[t]||0n)+n;
  assert.deepEqual([z.kind,z.G,z.n,z.cost,z.gates],[a.stop,b.G,a.r+1n,a.cost+b.cost,g]);ok++;
 }
}
console.log({ok,skip});
