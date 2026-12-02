// Direct checks of the exact source-return formula (not the unbounded proof).
const assert=require("node:assert/strict");
const T="1RB1LE1RC0RB0RD0RE1LD0LC1LF1LA0LA---".match(/.../g);
function run(q,l,r,n){l=[...l];r=[...r];for(let i=0;i<n;i++){
 const x=T[2*q+(l[0]||0)];assert.notEqual(x,"---","F1 queried");
 const w=+x[0];q=x.charCodeAt(2)-65;
 if(x[1]==="R")l=[r.shift()||0,w,...l.slice(1)];
 else{l=l.slice(1);r.unshift(w);}
}return {q,l,r};}
const trim=a=>a.join("").replace(/0+$/,"");
const words=["0000","1000","0111","1111"];
function enc(n){let out="";while(n){out+=words[n%4];n=Math.floor(n/4);}return out;}
function bits(s){return [...s].map(Number);}
const root=run(0,[],[],8);assert.equal(root.q,5);assert.equal(trim(root.l),"");assert.equal(trim(root.r),"111");
let checks=0;
for(let j=0;j<512;j++)for(const m of [2,3,7,19]){
 let k=0,t=j;while(t%4===3){k++;t=Math.floor(t/4);}
 const cost=8*k+2*m+(t%4===1?22:14);
 const z=run(5,[0,...bits(enc(j))],Array(m).fill(1),cost);
 assert.equal(z.q,5);assert.equal(trim(z.l),trim([0,...bits(enc(j+1))]));assert.equal(trim(z.r),"1".repeat(m+3));checks++;
}
console.log("checked exact returns:",checks);
// Optional full diagnostic census (potentially expensive).
if(process.argv.includes("--census")){
 const {classify}=require("./classify_raw46.cjs");
 const report=classify("1RB---1RC---0RD0RE1LD0LC------------",1000,6,true);
 assert.equal(report.stats.horizon,5534);
 assert.equal(report.accepted,5533);
 assert.equal(report.extraAccepted.length,35);
 assert.deepEqual(report.failed.map(x=>x.table),[T.join("")]);
 console.log(JSON.stringify(report,null,2));
}
