// Independent finite regression for the parameterized proof in C1Code9Sweep.md.
"use strict";
const assert = require("node:assert/strict");
const table = [7,6,11,17,14,9,20,16,24,7,22,2];
function step(c) {
  const x = table[2*c.q + Number(c.ones.has(c.h))];
  assert.notEqual(x,24,"E0 queried");
  if ((x>>1)&1) c.ones.add(c.h); else c.ones.delete(c.h);
  c.h += (x&1) ? 1 : -1;
  c.q = x>>2;
}
function checkpoint(n,h) {
  const ones = new Set();
  for(let i=1;i<=2*n;i++) ones.add(h+i);
  for(let i=2*n+2;i<=3*n+2;i++) ones.add(h+i);
  return {q:0,h,ones};
}
function same(c,d) {
  assert.equal(c.q,d.q); assert.equal(c.h,d.h);
  assert.deepEqual([...c.ones].sort((a,b)=>a-b),[...d.ones].sort((a,b)=>a-b));
}
const b={q:0,h:0,ones:new Set()};
for(let i=0;i<18;i++)step(b);
same(b,checkpoint(1,-2));
for(let n=1;n<=128;n++){
  const c=checkpoint(n,0);
  const t=3*n*n+15*n+14;
  for(let i=0;i<t;i++)step(c);
  same(c,checkpoint(n+1,-2));
}
console.log("Exact blank prefix and 128 parameterized finite regressions passed");
