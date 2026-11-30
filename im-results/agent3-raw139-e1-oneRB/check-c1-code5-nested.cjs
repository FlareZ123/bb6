"use strict";
const assert = require("node:assert/strict");
const p=[7,20,11,2,14,5,24,16,1,7,12,0];
function step(c){
  const v=p[2*c.q+Number(c.s.has(c.h))];assert.notEqual(v,24,"D0 queried");
  if(v>>1&1)c.s.add(c.h);else c.s.delete(c.h);
  c.h+=(v&1)?1:-1;c.q=v>>2;
}
function run(c,n){for(let i=0;i<n;i++)step(c);return c;}
function equal(c,q,h,s){assert.equal(c.q,q);assert.equal(c.h,h);assert.deepEqual([...c.s].sort((a,b)=>a-b),[...s].sort((a,b)=>a-b))}
const U=a=>(11*3**a-2*a+1)/2;
const T=k=>(11*3**k-2*k*k+12*k+5)/4;
let O=2;
for(let a=0;a<=10;a++){
  // Arbitrary inert left marker and arbitrary suffix beyond the preserved I/sentinel.
  const u=new Set([-3,-1,2*a+2,2*a+4,2*a+5]);
  equal(run({q:4,h:0,s:u},U(a)),4,-2,new Set([-3,2*a+2,2*a+4,2*a+5]));
  const o=new Set([-2,-1,0,2*a+1,2*a+3]);
  for(let j=1;j<=a;j++)o.add(2*j);
  equal(run({q:4,h:0,s:o},O),0,0,new Set([-2,-1,0,2*a+1,2*a+3]));
  O+=U(a);
}
const c=run({q:0,h:0,s:new Set()},4);
function bits(x){const s=new Set([0]);for(let j=0;x;j++,x>>=1)if(x&1)s.add(2*j+2);return s}
equal(c,4,0,bits(1));
for(let x=1;x<=2048;x++){
  let y=x,k=0;while(y&1){k++;y>>=1}
  run(c,T(k));equal(c,4,0,bits(x+1));
}
console.log("Exact U/O macros and authentic binary-counter regressions passed");
