"use strict";
const assert=require("node:assert/strict");
const {prefix,unprefix,step}=require("./positional.js");
// Direct recursive Spec.v arithmetic implementation, independent of the
// cumulative-coordinate recurrence. Stop before an actual hit.
function top(p){
  let a=[];while(!(p&1n)){a.push(p/2n+1n);p=p/2n-1n;}
  a.push((p+1n)/2n+3n,(p+1n)/2n);return a;
}
function direct(s){
  let out=[],r=s[0]+2n;
  for(let i=1;i<s.length;i++){
    if(r&1n){out.push((r+9n)/2n,s[i]+(r+3n)/2n,...s.slice(i+1));return {s:out,hit:false};}
    out.push(r/2n+2n);
    if(i===s.length-1){
      let P=s[i]+r/2n,Q=P+2n,hit=(Q&(Q-1n))===0n;
      return hit?{P,hit}:{s:out.concat(top(P)),P,hit};
    }
    r=s[i]+r/2n-2n;if(r<0n)r=0n;
  }
  throw Error("invalid state");
}
const n=Number(process.argv[2]||30000);
let s=[9n,10n],v=prefix(s),events=0;
for(let t=1;t<=n;t++){
  const a=step(v),b=direct(s);
  assert.equal(a.P,b.P,"event at "+t);assert.equal(a.hit,b.hit,"hit at "+t);
  if(a.P!==undefined)events++;
  if(a.hit){console.log("hit at "+t);break;}
  assert.deepEqual(unprefix(a.v),b.s,"state at "+t);
  v=a.v;s=b.s;
  if(t===n)console.log("PASS "+n+" source states, "+events+" top events");
}

let seed=123456789,hits=0,tops=0;
function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
for(let i=0;i<50000;i++){
  let n=2+rnd(14),s=Array.from({length:n},(_,j)=>BigInt((j===n-1?1:2)+rnd(400)));
  let a=step(prefix(s)),b=direct(s);
  assert.equal(a.hit,b.hit);assert.equal(a.P,b.P);
  if(a.P!==undefined)tops++;
  if(a.hit){hits++;continue;}
  assert.deepEqual(unprefix(a.v),b.s);
}
console.log("PASS 50000 generated valid stacks, "+tops+" top events, "+hits+" hits");
