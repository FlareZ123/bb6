"use strict";
const assert=require("node:assert/strict");
const {pack,unpack,sectionRLE,reference}=require("./section-rle.js");
const {plain}=require("./section-affine.js");
const {join,classify,driveOdd}=require("./nested-odd.js");
const variants=["0RE","1LB","0RB","1LA","1RA","0RA","1LC","0LC","0LE"];
const lc=require("./section-1LC.js"),df=require("./section-defect.js");
const step=(f,G)=>f==="1LC"?lc.section1LC(G):f==="0LC"||f==="0LE"?df.sectionDefect(f,G):plain(f,G,sectionRLE);
const stringify=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
const eq=(a,b)=>assert.equal(stringify(a),stringify(b));
const runs=g=>pack(g).map(([s,n])=>[s,BigInt(n)]);
function direct(f,G,n){let cost=0n;for(let i=0;i<n;i++){let q=step(f,G);cost+=q.cost;G=q.G;if(!G)return {G,cost};}return {G,cost}}
function test(){
 let seed=123456789;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 for(const f of variants){
  if(["1LC","0LC","0LE"].includes(f)){
   for(let i=0;i<12000;i++){const G=Array.from({length:rand(20)},()=>rand(8));if(i%2===0)G.unshift(1,...Array(rand(6)).fill(2));const q=step(f,runs(G)),r=f==="1LC"?lc.sim(G):df.sim(f,G);eq(q.G,r.G);eq(q.cost,r.cost);eq(q.gates,r.gates);}
  }else for(let i=0;i<2000;i++){
   const G=Array.from({length:rand(48)},()=>rand(8)),q=sectionRLE(f,pack(G)),r=reference(f,G);
   eq(q.G&&unpack(q.G),r.G);eq(q.cost,r.cost);eq(q.gate,r.gate);eq(q.gates,r.gates);
  }
  for(let i=0;i<800;i++){
   const U=runs(Array.from({length:rand(24)},()=>rand(8))),n=BigInt(rand(15)),m=BigInt(rand(15)+3);
   const p=step(f,U),G=join([[3,n],[2,1n],[0,1n],[3,m]],U),kind=classify(p.G);
   const r=direct(f,G,kind==="odd"?5:4);
   if(kind==="odd"){eq(r.G,join([[3,n+6n],[2,1n],[0,1n],[3,m-3n]],p.G));eq(r.cost,p.cost+50n*n+10n*m+254n);}
   if(kind==="even"){eq(r.G,join([[2,1n],[0,1n],[3,n+3n],[4,1n],[3,m-1n]],p.G.slice(2)));eq(r.cost,p.cost+40n*n+10n*m+171n);}
   if(kind==="halt"){eq(r.G,null);eq(r.cost,p.cost+34n*n+4n*m+152n);}
  }
  const r=driveOdd(f,10000n,step,100000),d=direct(f,runs([2,0,2]),10000);
  eq(r.G,d.G);eq(r.cost,d.cost+32n);eq(r.n,10000n);console.log(f,"checks pass");
 }
}
if(process.argv[2]==="test")test();
else{
 const f=process.argv[2]||"0RE",exp=Number(process.argv[3]||18),budget=Number(process.argv[4]||150000);
 assert(variants.includes(f));assert(Number.isSafeInteger(exp)&&exp>=0&&exp<=1000);
 const r=driveOdd(f,10n**BigInt(exp),step,budget);
 delete r.events;
 console.log(stringify(r));
}
