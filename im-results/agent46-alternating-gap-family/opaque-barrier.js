"use strict";
// MARK is a reserved cut marker in a generated prefix, never passed to the scanner.
const D=require("./mixed-dirty-clock.js"),N=require("./nested-odd.js"),E=require("./odd-rank-extended.js"),{step}=require("./test-mixed-dirty-clock.js");
const MARK=14,cut=[[MARK,1n]];
function scanOne(f,t,g){
 if(E.variants.includes(f))return E.scan(f,t,g)?.[0]??null;
 switch(t){
 case "copy":case "inc":return "copy";
 case "A":return g===0||g>=4?"copy":g===1?"F":g===2?"2":"A";
 case "2":return g===0?"20":g===1?"2":g===2?"A":"copy";
 case "20":return g===0?"A":"copy";
 case "F":return g===0?null:g===1&&f==="1LA"?"A":g===1&&f==="1LB"?"inc":"copy";
 default:throw Error("scan phase "+t);
 }
}
const copying=t=>t==="copy"||Array.isArray(t)&&t[0]==="copy";
function prefixState(f,G){
 if(G.at(-1)?.[0]!==MARK||G.at(-1)[1]!==1n)throw Error("missing unique opaque cut");
 let t=E.variants.includes(f)?["A",1]:"A";
 for(let j=0;j<G.length-1;j++){
  const [g,n]=G[j];if(g===MARK||n<=0n)throw Error("bad opaque word");
  let i=0n;const seen=new Map();
  while(i<n&&!copying(t)&&t!==null){
   const key=JSON.stringify(t),old=seen.get(key);
   if(old!==undefined){const period=i-old,k=(n-i)/period;if(k>0n){i+=k*period;continue}}
   else seen.set(key,i);
   t=scanOne(f,t,g);i++;
  }
  if(t===null||copying(t))break;
 }
 return t;
}
function opaqueStep(f,G){
 const t=prefixState(f,G);
 if(t!==null&&!copying(t))return {kind:"expose",state:t};
 const q=step(f,G.slice(0,-1));
 if((q.G===null)!==(t===null))throw Error("opaque scan/section mismatch");
 return {...q,G:q.G===null?null:N.join(q.G,cut)};
}
function leaf(y){
 if(typeof y!=="bigint"||y<1n)throw Error("barrier needs a positive run");
 const G=N.join([[2,1n],[3,y]],cut),Q=N.join([[3,1n],[2,1n],[0,1n],[3,y-1n]],cut);
 return {depth:0,r:0n,ell:0n,D:1n,C:0n,e:37n,Q,G,leadingAt(t){if(t!==0n)throw Error("leaf time");return 0n},part(t){if(t!==0n)throw Error("leaf time");return {G,ell:0n,cost:0n,tag:null}}};
}
function stack(types,slacks,y){
 if(types.length!==slacks.length)throw Error("shape");
 let u=leaf(y);
 for(let i=types.length-1;i>=0;i--)u=D.make(types[i],u.D+D.offset[types[i]]+slacks[i],u);
 return u;
}
function firstEvent(f,m,V,record=false){return D.firstEvent(f,m,V,opaqueStep,record,{opaque:true})}
function expand(G,U){if(G===null)return null;if(G.at(-1)?.[0]!==MARK)throw Error("missing cut");return N.join(G.slice(0,-1),U)}
module.exports={MARK,cut,scanOne,copying,prefixState,opaqueStep,leaf,stack,firstEvent,expand};
