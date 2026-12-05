"use strict";
const D=require("./mixed-dirty-clock.js"),A=require("./section-affine.js"),S=require("./section-rle.js"),L=require("./section-1LC.js"),F=require("./section-defect.js"),N=require("./nested-odd.js");
const step=(f,G)=>f==="1LC"?L.section1LC(G):["0LC","0LE"].includes(f)?F.sectionDefect(f,G):A.plain(f,G,S.sectionRLE);
function direct(f,G,limit=30000){let n=0n,cost=0n,gates={};for(let k=0;k<limit;k++){let q=step(f,G);cost+=BigInt(q.cost);for(const [i,v]of Object.entries(q.gates??{}))gates[i]=(gates[i]??0n)+BigInt(v);G=q.G;if(!G)return {kind:"halt",G,n,cost,gates};n++;if(N.classify(G)==="even")return {kind:"even",G,n,cost,gates}}throw Error("direct cap")}
function compare(f,m,V){const a=D.firstEvent(f,m,V,step),b=direct(f,D.word("20",m,V.G));if(a.kind!==b.kind||a.n!==b.n||a.cost!==b.cost||!D.eq(a.G,b.G)||!D.eq(a.gates,b.gates))throw Error(D.ser({f,m,V:V.G,a,b}));return a}
function check(){
 let cells=new Map(),phase=0,stackCount=0;
 function explore(types,ss){
  const V=D.withSlacks(types,ss);stackCount++;
  let G=V.G,cost=0n;
  for(let j=0n;j<=V.r;j++){
   const p=V.part(j);
   if(!D.eq(G,p.G)||cost!==p.cost||V.leadingAt(j)!==p.ell)throw Error(D.ser({types,ss,j,G,p,cost}));
   const q=step("0RE",G);if(!q.G||Object.keys(q.gates??{}).length)throw Error("funded phase gate");
   if(j===V.r){if(!D.eq(q.G,N.join(D.lit("20"),V.Q))||BigInt(q.cost)!==V.e||cost!==V.C)throw Error("full end");}
   else if(N.classify(q.G)!=="odd")throw Error("premature even");
   G=q.G;cost+=BigInt(q.cost);phase++;
  }
  for(let m=0n;m<=V.D;m++){
   const z=D.collisionInfo(m,V);
   const k=z.kind==="full"?"full:"+types.length:[z.row,String(z.s),String(z.h.r<3n?z.h.r:3n),String(Math.min(2,z.h.u.depth)),String(z.h.p.slack===0n),types[0],z.p.tag].join("/");
   if(!cells.has(k))cells.set(k,{m,V});
  }
 }
 for(const t1 of D.tags)for(const t2 of D.tags)for(let s1=0;s1<=4;s1++)for(const s2 of [0,1])explore([t1,t2],[BigInt(s1),BigInt(s2)]);
 for(const t1 of D.tags)for(const t2 of D.tags)for(const t3 of D.tags)for(let s1=0;s1<=4;s1++)for(const s2 of [0,1])explore([t1,t2,t3],[BigInt(s1),BigInt(s2),0n]);
 const by={},kinds={};let tests=0,maxDirect=0;
 for(const {m,V}of cells.values())for(const f of D.variants){
  const a=compare(f,m,V);tests++;by[a.row??"full"]=(by[a.row??"full"]??0)+1;
  kinds[f+":"+a.kind]=(kinds[f+":"+a.kind]??0)+1;maxDirect=Math.max(maxDirect,a.direct);
 }
 let seed=17;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};let randomHalt=0;
 for(let i=0;i<1000;i++){
  const depth=2+rand(3),ts=Array.from({length:depth},()=>D.tags[rand(D.tags.length)]),ss=Array.from({length:depth},()=>BigInt(rand(5))),V=D.withSlacks(ts,ss),m=BigInt(rand(Number(V.D)+3)),f=D.variants[rand(9)];
  randomHalt+=+(compare(f,m,V).kind==="halt");
 }
 return {stackCount,phase,cells:cells.size,tests,by,kinds,maxDirect,randomTests:1000,randomHalt};
}
if(require.main===module)console.log(JSON.stringify(check(),null,2));
module.exports={step,direct,compare,check};
