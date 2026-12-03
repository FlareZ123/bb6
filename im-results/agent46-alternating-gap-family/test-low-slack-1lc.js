"use strict";
const assert=require("node:assert/strict");
const {lowSlack1LC}=require("./low-slack-1lc.js");
const {cleanRuns,oddPrefixBorrow}=require("./borrowed-counters.js");
const {section1LC}=require("./section-1LC.js");
let ok=0;
for(let k=4;k<=6;k++){
 let p=5n**BigInt(k-1);
 for(let r of [3n,4n,5n,6n,12n,p/2n,p-1n])
 for(let s=0n;s<4n;s++)for(let v=0n;v<6n;v++)for(let w=0n;w<4n;w++)for(let u of [0n,2n]){
  let x=[9n*(p-1n-r)+5n,...Array.from({length:k},(_,i)=>(i===k-1?1n:9n*5n**BigInt(k-i-2))+([s,v,w,u][i]??3n))];
  let z=lowSlack1LC(x);
  let stats={calls:0,budget:100000,depth:0,wraps:0,wrapped:0n,countdowns:0};
  let a=oddPrefixBorrow("1LC",cleanRuns(x),10n**20n,(f,G)=>section1LC(G),stats),b=section1LC(a.G),g={...a.gates};
  for(let [t,n] of Object.entries(b.gates))g[t]=(g[t]||0n)+n;
  assert.deepEqual(z,{kind:a.stop,G:b.G||a.G,N:a.r+(b.G?1n:0n),C:a.cost+b.cost,gates:g});
  assert.equal(z.kind==="halt",s===0n&&v===0n);
  ok++;
 }
}
console.log({ok});
