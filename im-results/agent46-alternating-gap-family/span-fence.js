"use strict";
// Global monotone gap-span and a finite-cell fence.
const base=require("./odd-rank.js"),ext=require("./odd-rank-extended.js");
const {plain}=require("./section-affine.js"),{sectionRLE}=require("./section-rle.js"),{section1LC}=require("./section-1LC.js"),{sectionDefect}=require("./section-defect.js");
const variants=base.variants.concat(ext.variants);
function graph(f,parity,offset=1){
 const extended=ext.variants.includes(f),states=[],map=new Map(),edges=[];
 function id(s){let k=JSON.stringify(s);if(!map.has(k)){map.set(k,states.length);states.push(s)}return map.get(k)}
 const start=id(extended?[["A",1],parity]:parity),end=id(null);
 const wt=w=>w.reduce((s,g)=>s+g+offset,0);
 function acts(s,g){
  if(extended)return ext.action(f,s,g).filter(([u])=>g!==null||u[0][0]==="copy");
  if(g===null){let w=base.end(f,s);return w===null?[]:[[null,w]]}
  let a=base.action(f,s,g);return a===null?[]:[a];
 }
 for(let i=0;i<states.length;i++){
  const s=states[i];if(s===null)continue;
  for(let [u,w] of acts(s,null))edges.push([i,end,wt(w),null]);
  for(let g=0;g<=14;g++){
   const a=acts(s,g);
   if(g===14){
    const c=acts(s,g+1);
    // Check affine continuation at boundary of the analytically uniform branch.
    if(a.length!==c.length||a.some(([u,w],j)=>JSON.stringify(u)!==JSON.stringify(c[j][0])||wt(w)+1!==wt(c[j][1])))throw Error("large gap branch");
   }
   for(let [u,w] of a)edges.push([i,id(u),wt(w)-g-offset,g]);
  }
 }
 const co=new Set([end]);for(let prev=-1;prev!==co.size;){prev=co.size;for(let [u,v] of edges)if(co.has(v))co.add(u)}
 return {states,co,edges:edges.filter(([u,v])=>co.has(u)&&co.has(v)),start,end,initial:parity===0?2+2*offset:0};
}
function prove(f,parity,offset=1){
 const {states,co,edges,start,end,initial}=graph(f,parity,offset);
 let d=Array(states.length).fill(Infinity);d[start]=initial;
 for(let i=0;i<co.size-1;i++){let change=false;for(let [u,v,c] of edges)if(d[u]+c<d[v]){d[v]=d[u]+c;change=true}if(!change)break}
 for(let [u,v,c] of edges)if(!Number.isSafeInteger(d[u])||!Number.isSafeInteger(d[v])||d[v]>d[u]+c)throw Error("no potential "+f+" "+parity+" "+offset);
 if(d[start]!==initial||d[end]<0)throw Error("bad bound");
 return {parity,offset,minimum:d[end],states:co.size,edges:edges.length,potential:[...co].sort((a,b)=>a-b).map(i=>[i,d[i]])};
}
const span=(G,offset=1)=>G.reduce((s,[g,n])=>s+BigInt(g+offset)*n,0n);
const step=(f,G)=>f==="1LC"?section1LC(G):ext.variants.includes(f)?sectionDefect(f,G):plain(f,G,sectionRLE);
function clean(G){
 let i=0;function one(g){if(G[i]?.[0]!==g||G[i][1]!==1n)return false;i++;return true}
 if(!one(2)||!one(0))return null;
 let xs=[];
 for(let j=0;j<4;j++){let n=0n;if(G[i]?.[0]===3)n=G[i++][1];xs.push(n);if(j===3){if(!one(2)||i!==G.length)return null}else if(G[i]?.[0]===4){
  // Consecutive separators mean zero counters; unpack only this bounded marker run.
  let k=G[i][1];if(k>BigInt(3-j))return null;
  i++;for(let t=1n;t<k;t++){xs.push(0n);j++}
 }else return null}
 return xs.length===4?xs:null;
}
function fence(f,certificate){
 if(certificate.f!==f||certificate.depth!==3)throw Error("wrong receipt");
 const H=certificate.cells.filter(c=>c.kind==="halt"&&c.xs.every(x=>!x[1]));
 let keys=new Set(H.map(c=>c.xs.map(x=>x[0]).join(",")));
 let max=BigInt(Math.max(...H.map(c=>22+4*c.xs.reduce((s,x)=>s+x[0],0))));
 let G=[[2,1n],[0,1n],[2,1n]],n=0,cost=32n,cleanCount=0;
 const weights=[prove(f,0),prove(f,1)];
 while(span(G)<=max){
  let x=clean(G);if(x){cleanCount++;if(keys.has(x.join(",")))throw Error("authentic halt cell "+f+" "+x)}
  let out=step(f,G);if(!out.G)throw Error("authentic halt before fence");
  const parity=out.G[0]?.[0]===2?0:1;
  if(span(out.G)-span(G)<BigInt(weights[parity].minimum))throw Error("span violation");
  G=out.G;cost+=out.cost;n++;
  if(n>100000)throw Error("fence budget");
 }
 return {f,finiteCells:keys.size,maxSpan:String(max),returns:n,primitiveMoves:String(cost),endpointSpan:String(span(G)),cleanCount,endpoint:G.map(([g,k])=>[g,String(k)]),weights};
}
function run(){return variants.map(f=>fence(f,require("./depth-three-"+f+"-certificate.json")))}
module.exports={graph,prove,span,step,clean,fence,run};
if(require.main===module)console.log(JSON.stringify(run()));
