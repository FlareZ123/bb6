"use strict";
const {section1LC}=require("./section-1LC.js");
const {sectionDefect}=require("./section-defect.js");
const p5=k=>5n**BigInt(k);
function classifyFundedLC(f,x){
 const k=x.length-1,p=p5(k-1),m=x[0];
 if(k<2||!["0LC","1LC"].includes(f)||x.some(n=>typeof n!=="bigint"||n<0n))throw Error("domain");
 const s=i=>x[i]-(i===k?1n:9n*p5(k-i-1));
 for(let i=1;i<=k;i++)if(s(i)<0n)throw Error("inner counter unfunded");
 if(f==="1LC")return m<9n*p&&m%9n===5n&&s(1)===0n&&(m===9n*p-4n||k>=3&&s(2)===0n)?"halt":"even";
 return (s(1)===0n&&(m===9n*p-13n||m===9n*p-9n||m===9n*p-4n)||s(1)===2n&&m===9n*p-4n)?"halt":"even";
}
function clean(x){
 let G=[[2,1n],[0,1n]];const push=(g,n)=>{if(!n)return;if(G.at(-1)?.[0]===g)G.at(-1)[1]+=n;else G.push([g,n])};
 for(let i=0;i<x.length;i++){if(i)push(4,1n);push(3,x[i])}push(2,1n);return G;
}
function direct(f,x){
 let G=clean(x);for(let n=0;n<Number(p5(x.length))+100;n++){let z=f==="1LC"?section1LC(G):sectionDefect(f,G);if(!z.G)return "halt";G=z.G;if(G[0][0]===2)return "even"}throw Error("diagnostic horizon");
}
function check(){
 let count=0,halts=0;const byDepth={};
 for(let k=2;k<=4;k++){
  const p=Number(p5(k-1)),ms=k===2?Array.from({length:9*p+1},(_,i)=>i):[...new Set([0,1,9*p,...[0,1,p-4,p-3,p-2,p-1].flatMap(q=>Array.from({length:9},(_,b)=>9*q+b))])];
  for(const m of ms)for(const s of (k===4?[0,1,2]:[0,1,2,3,4]))for(const v of [0,1])for(const f of ["0LC","1LC"]){
   let x=[BigInt(m)];for(let i=1;i<=k;i++)x.push((i===k?1n:9n*p5(k-i-1))+BigInt(i===1?s:i===2?v:1));
   const a=classifyFundedLC(f,x),b=direct(f,x);if(a!==b)throw Error(JSON.stringify({f,k,m,s,v,a,b}));count++;halts+=+(a==="halt");byDepth[k]=(byDepth[k]??0)+1;
  }
 }
 return {count,halts,byDepth};
}
module.exports={classifyFundedLC,check};
if(require.main===module)console.log(JSON.stringify(check()));
