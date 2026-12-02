// H023 prepared-root obstruction. Node.js, no dependencies.
"use strict";
const assert = require("node:assert/strict");
const literal = "1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB";
const table = literal.replaceAll("_","").match(/.{3}/g).map(s =>
  s==="---" ? null : [s.charCodeAt(2)-65,BigInt(s[0]),s[1]==="R" ? -1 : 1]);
const ones=m=>(1n<<BigInt(m))-1n;
const pairs=k=>ones(2*k)/3n;
const U=(p,m)=>pairs(p)+(ones(m)<<BigInt(2*p));
const A=k=>2n*pairs(k);
function move(c) {
  let {q,a,l,r}=c;
  const tr=table[2*q+a];
  if(!tr) return null;
  const [p,w,d]=tr;
  return d===1 ? {q:p,a:Number(r&1n),l:2n*l+w,r:r>>1n}
               : {q:p,a:Number(l&1n),l:l>>1n,r:2n*r+w};
}
function liveAfter(c,n) {
  for(let i=0;i<n;i++) { c=move(c); assert(c,"early halt"); }
  return c;
}
function haltQuery(c,limit) {
  for(let i=1;i<=limit;i++) {
    const d=move(c);
    if(!d) return {query:i,last:c};
    c=d;
  }
  throw Error("not halted within limit");
}
function root(p,m){return {q:3,a:0,l:0n,r:4n*U(p,m)};}
function edge(z,k){return {q:4,a:0,l:A(k)<<BigInt(z-1),r:ones(6)};}
const cases=[
  [4,16,1190,1338],
  [34,50,12842,13318],
  [42,46,12388,12860],
  [50,42,12030,12498],
  [58,38,11768,12232],
  [66,34,11602,12062],
  [80,72,41602,42370],
  [88,68,41220,41984],
  [98,14,19072,19488],
  [106,10,18906,19318]
];
for(const [z,k,eTime,rootTime] of cases){
  const c=root(k-4,z+1);
  const e=edge(z,k);
  assert.deepEqual(liveAfter(c,rootTime-eTime),e);
  const h=haltQuery(e,eTime);
  assert.equal(h.query,eTime);
  assert.equal(h.last.q,1);
  assert.equal(h.last.a,1);
  assert.equal(haltQuery(c,rootTime).query,rootTime);
}
console.log("10 exact prepared Good-root halts, including query 1338; no blank reachability asserted.");
