"use strict";
const assert=require("node:assert/strict");
const {plain}=require("./section-affine.js"),{section1LC}=require("./section-1LC.js"),{sectionDefect}=require("./section-defect.js");
const {join,driveOdd,classify}=require("./nested-odd.js");
const {leading3,oddPrefixBorrow,driveBorrow,cleanRuns,firstEvenClean,haltLiftCost}=require("./borrowed-counters.js");
const fs=["0RE","1LB","0RB","1LA","1RA","0RA","1LC","0LC","0LE"];
const step=(f,G)=>f==="1LC"?section1LC(G):["0LC","0LE"].includes(f)?sectionDefect(f,G):plain(f,G);
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const eq=(a,b)=>assert.equal(ser(a),ser(b));
let seed=12345678,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
function stats(){return {calls:0,budget:200000,depth:0,wraps:0,wrapped:0n,countdowns:0}}
function direct(f,G,L,B=null){
 let r=0n,cost=0n,gates={};
 const done=stop=>({G,r,cost,gates,stop});
 while(r<L){
  if(B!==null&&B-3n*r+leading3(G)<1n)return done("deficit");
  const q=step(f,G),kind=classify(q.G);
  if(kind!=="odd")return done(kind);
  if(B!==null&&B-3n*(r+1n)+leading3(q.G)<0n)return done("deficit");
  G=q.G;r++;cost+=q.cost;for(const [k,v] of Object.entries(q.gates))gates[k]=(gates[k]||0n)+v;
 }
 return done("limit");
}
let checks=0,clean=0,cylinders=0;
for(const f of fs){
 for(let i=0;i<500;i++){
  const U=join(...Array.from({length:rand(20)},()=>[[rand(7),1n]]));
  const G=join([[3,BigInt(rand(10))],[2,1n],[0,1n],[3,BigInt(rand(60)+1)]],U);
  const L=BigInt(rand(200)+1),B=i%4===0?null:BigInt(rand(250)-20);
  eq(oddPrefixBorrow(f,G,L,step,stats(),B),direct(f,G,L,B));checks++;
 }
 for(let k=0;k<=4;k++)for(let t=0;t<5;t++){
  const xs=Array.from({length:k+1},(_,i)=>(i===k?1n:9n*5n**BigInt(k-i-1))+BigInt(t===0?0:rand(20)));
  const e=firstEvenClean(xs),G=cleanRuns(xs),r=direct(f,G,e.n);
  assert.equal(r.stop,"even");assert.equal(r.r,e.n-1n);
  const q=step(f,r.G);eq(q.G,e.G);assert.equal(r.cost+q.cost,e.cost);
  assert.equal(Object.keys(r.gates).length+Object.keys(q.gates).length,0);clean++;
 }
 for(let t=0;t<20;t++){
  const W=join(...Array.from({length:rand(20)},()=>[[rand(12),1n]]));
  const n=BigInt(rand(20)),G=join([[3,n],[2,1n],[0,1n],[3,12n],[4,1n],[3,2n],[4,1n]],W);
  const r=direct(f,G,36n);assert.equal(r.stop,"halt");assert.equal(r.r,35n);eq(r.G,join([[3,43n+n],[1,1n],[0,1n]],W));
  const q=step(f,r.G);assert.equal(q.G,null);assert.equal(r.cost+q.cost,8938n+354n*n);assert.equal(Object.keys(r.gates).length,0);cylinders++;
 }
 for(const m of [65n,66n,100n]){
  const W=[[3,2n],[2,1n]],G=join([[2,1n],[0,1n],[3,m],[4,1n],[3,12n],[4,1n],[3,2n],[4,1n]],W);
  const r=oddPrefixBorrow(f,G,184n,step,stats());assert.equal(r.stop,"halt");assert.equal(r.r,183n);
  const q=step(f,r.G);assert.equal(q.G,null);assert.equal(r.cost+q.cost,haltLiftCost(9313n,36n,m,0n));assert.equal(Object.keys(r.gates).length,0);cylinders++;
 }
 const a=driveOdd(f,10n**18n,step,200000),b=driveBorrow(f,10n**18n,step,200000);
 eq({n:a.n,cost:a.cost,G:a.G,gates:a.gates,even:a.even,halt:a.halt},{n:b.n,cost:b.cost,G:b.G,gates:b.gates,even:b.even,halt:b.halt});
 console.log(f,"old direct calls",a.stats.calls,"borrowed",b.stats.calls);
}
console.log("odd-prefix comparisons",checks,"clean events",clean,"halt cylinders",cylinders);
