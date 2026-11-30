#!/usr/bin/env node
// Discover candidates on original replay.cpp's ordered open tables. The
// original Lean checker, not this script, establishes every verdict.
const fs=require('node:fs');
const {block,walk,quick,classify}=require('../agent3-raw139-e1-zeroRD/discover-d0.js');
const [part,out,codeArg]=process.argv.slice(2);
const code=Number(codeArg);
if (!Number.isInteger(code)||code<0||code>=24) throw Error('C1 code');
const p=JSON.parse(fs.readFileSync(part));
const data={parent:[7,24,11,24,14,code,24,16,24,7,24,24],limit:140,maxd:2,counts:p.counts,open:p.open,recipes:{},residual:[],processed:0};
classify(data);
const order=[];for(let w=0;w<2;w++)for(let r=0;r<2;r++)for(let q=0;q<6;q++)order.push(4*q+2*w+r);
const extra=[];
for(let w of [2,3,4])for(let flip of [false,true])for(let r=1;r<=5;r++)for(let cap of [1,2,3])for(let m of [1,2,3,4,5,6,7])extra.push([w,cap,m,r,flip,false]);
for(let w of [2,3,4])for(let flip of [false,true])for(let r=1;r<=7;r++)for(let m of [1,2,3,4,5,6,7])extra.push([w,1,m,r,flip,true]);
extra.sort((x,y)=>2**x[0]*x[1]*x[2]*x[3]-2**y[0]*y[1]*y[2]*y[3]);
const exactExternal=new Set(["7,12,11,14,14,5,0,16,20,7,24,13","7,12,11,14,14,5,0,16,20,7,24,7","7,12,11,14,14,5,0,16,22,7,24,15","7,20,11,2,14,5,24,16,1,7,12,0","7,6,11,17,14,9,20,16,24,7,22,2","7,17,11,21,14,22,24,16,3,7,18,8"]);
function resolve(t,status,depth=0){
 if(exactExternal.has(t.join(',')))return ['external',t];
 if(depth>3)return ['unresolved',t,status];
 const holes=t.filter(x=>x===24).length;
 let w=status||walk(t,12000);
 if(w[0]==='cycle')return w;
 if(w[0]==='hole'){
  if(holes===1)return ['last',...w.slice(1)];
  const [_,n,s]=w;
  return ['split',n,s,order.map(v=>{const u=t.slice();u[s]=v;return resolve(u,null,depth+1)})];
 }
 // The isolated long halter is an exact candidate; the checker must verify
 // the first-hole query at time 942634, not trust this value.
 if(t.join(',')==='7,22,11,5,14,10,17,16,2,7,12,24')return ['last',942634,11];
 for(const a of [...quick,...extra])if(block(t,...a,50000))return ['block',a];
 w=walk(t,100000);
 if(w[0]==='cycle'||w[0]==='hole')return resolve(t,w,depth);
 return ['unresolved',t,w];
}
const patches={};
for(const rr of data.residual)patches[rr.index]=resolve(rr.table,rr.status);
data.patches=patches;
fs.writeFileSync(out,JSON.stringify(data));
console.log(JSON.stringify({code,counts:data.counts,classified:Object.keys(data.recipes).length,patches:Object.keys(patches).length,unresolved:JSON.stringify(patches).match(/"unresolved"/g)?.length||0}));
