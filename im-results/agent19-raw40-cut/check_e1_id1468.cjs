#!/usr/bin/env node
"use strict";
// Exact finite premises for the two-segment crossing-splicing certificate.
// No extrapolation, floating point, randomized testing, or assumed future trace.
const assert = require("node:assert/strict");
const table = "1RB1RE_1RC1RC_0RD0RA_1LD1LA_1RF0LE_1RB---";
const p = table.replaceAll("_","").match(/.../g).map(s =>
  s==="---" ? null : [+s[0], s[1]==="R" ? 1 : -1, s.charCodeAt(2)-65]);
const entry=13616, period=10332, cuts=[[11,51],[130,140]];
const N="00011", tape=new Map(), crossings=new Map(), departures=new Map();
let h=0,q=0,start,end,H;
const get=(T,x)=>T.get(x)||0;
const word=(T,a,b)=>Array.from({length:b-a},(_,i)=>get(T,a+i)).join("");
const snap=()=>({h,q,t:new Map(tape)});
for(let n=0;n<=entry+period;n++){
  if(n===entry){start=snap();H=h;}
  if(n===entry+period){end=snap();break;}
  const m=p[2*q+get(tape,h)];
  assert(m,"unassigned query at step "+n);
  if(n>=entry){
    const e=Math.min(h,h+m[1])-H;
    if(!crossings.has(e))crossings.set(e,[]);
    crossings.get(e).push([m[1],m[2]]);
    departures.set(h-H,(departures.get(h-H)||0)+1);
  }
  if(m[0])tape.set(h,1);else tape.delete(h);
  h+=m[1];q=m[2];
}
function family(n){
  return "11"+"0".repeat(7)+"11"+N.repeat(20+8*n)
    +"0".repeat(12)+"11"+N.repeat(4+2*n)+"0".repeat(10)+"1111";
}
function checkFamily(s,k){
  assert.equal(s.q,0);
  const r=family(k),expected=new Map();
  for(let i=1;i<=3;i++)expected.set(s.h-i,1);
  for(let i=0;i<r.length;i++)if(r[i]==="1")expected.set(s.h+1+i,1);
  assert.deepEqual([...s.t].sort((a,b)=>a[0]-b[0]),[...expected].sort((a,b)=>a[0]-b[0]));
}
assert.equal(start.h,-88);assert.equal(end.h,-120);
checkFamily(start,0);checkFamily(end,1);
// Copying cells (a,b] inserts b-a cells. Both heads must lie to their left.
// Equality of exact chronological boundary crossing lists is the splicing premise.
const details=cuts.map(([a,b])=>{
  assert(a<b&&a>=0&&end.h<H+a+1);
  assert.deepEqual(crossings.get(a),crossings.get(b));
  assert(crossings.get(a).length>0);
  let cost=0;for(let i=a+1;i<=b;i++)cost+=departures.get(i)||0;
  return {a,b,crossings:crossings.get(a).length,cost,
    input:word(start.t,H+a+1,H+b+1),output:word(end.t,H+a+1,H+b+1)};
});
assert.deepEqual(details.map(x=>x.cost),[2560,336]);
assert.equal(details[0].input,N.repeat(8));
assert.equal(details[1].input,N.repeat(2));
// Normalize a word expression U0 B0^k U1 B1^k U2 by moving
// cyclically matching literal bits left of each variable block to its right.
// This is exact by x (V x)^k = (x V)^k x, for all natural k.
function normalize(s,extra,acc){
  const terms=[];let prev=0;
  for(let [a,b] of cuts){
    acc+=word(s.t,H+1+prev,H+1+a);
    let block=word(s.t,H+1+a,H+1+b);
    acc+=block.repeat(extra+1);
    let tail="";
    while(acc&&block&&acc.at(-1)===block.at(-1)){
      const x=acc.at(-1);
      acc=acc.slice(0,-1);block=x+block.slice(0,-1);tail=x+tail;
    }
    terms.push([acc,block]);acc=tail;prev=b;
  }
  const last=Math.max(...start.t.keys(),...end.t.keys(),H+prev);
  acc+=word(s.t,H+1+prev,last+1);
  return {terms,tail:acc.replace(/0+$/,"")};
}
const input=normalize(start,1,"");
const output=normalize(end,0,word(end.t,end.h+1,H+1));
assert.deepEqual(input,output);
console.log(JSON.stringify({table,entry,period,initialHead:start.h,finalHead:end.h,
  details,recurrenceCost:"10332+2896*k",normalForm:input},null,2));
