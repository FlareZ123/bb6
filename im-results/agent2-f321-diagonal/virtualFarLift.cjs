#!/usr/bin/env node
"use strict";
const assert = require("node:assert/strict");
const {sieve} = require("./affineFarOneSieve.cjs");

const expected = [79,77,73,75,79,79,75,89,97,93,73,83,77,95,81];
const results=[];
for(let i=1;i<=15;i++){
  const r=sieve(0,2**24,256,3*i);
  assert.equal(r.fail,null);
  assert.equal(r.maxP,expected[i-1]);
  results.push(r);
}
const uniform=Math.max(...results.map(r=>r.maxP));
assert.equal(uniform,97);
if(process.argv.includes("--full")){
  const r=sieve(0,2**32);
  assert.equal(r.fail,null);assert.equal(r.maxP,117);
}
function lift(k,j,s0){
  const P=4n**j,x=42n*k+44n;
  assert.equal(44n*(P-1n)%42n,0n);
  assert.equal(2n*(P-1n)*x%7n,0n);
  return {b:P*k+44n*(P-1n)/42n,s:s0+2n*(P-1n)*x/7n+3n*j};
}
function replay(k,j,s0){
  const {b,s}=lift(k,j,s0);
  let u=42n*b+44n,v=126n*b+146n+14n*s0;
  for(let i=0n;i<j;i++){
    assert.equal(u%4n,0n);assert.equal(v%2n,0n);
    u/=4n;v+=3n*u+42n;
  }
  assert.equal(u,42n*k+44n);
  assert.equal(v,126n*k+146n+14n*s);
  assert.equal(s%3n,0n);
  assert(s>45n);
  return {b,s};
}
function census(bound,maxDepth,s0s){
  let total=0n,rows=[];
  for(let j=3n;;j+=3n){
    const P=4n**j,c=44n*(P-1n)/42n;
    if(c>=bound)break;
    const hi=(bound-1n-c)/P;
    let lo=0n;
    while(24n*lo+18n+2n*j<=maxDepth)lo++;
    if(lo>hi)continue;
    for(const s0 of s0s){
      const a=replay(lo,j,s0),z=replay(hi,j,s0);
      assert(a.b<bound&&z.b<bound);
      // Monotonicity in k supplies the interior validity from these bounds.
      assert(lo>=3n&&hi<2n**26n&&z.s<2n**36n);
      assert(7n*z.s+42n*hi+58n<2n**40n);
      assert(24n*lo+25n>=97n);
    }
    const count=(hi-lo+1n)*BigInt(s0s.length);
    total+=count;
    rows.push({j,lo,hi,count});
  }
  return {total,rows};
}
const old=census(2n**32n,117n,[0n]);
const newer=census(2n**24n,97n,Array.from({length:15},(_,i)=>3n*BigInt(i+1)));
assert.equal(old.total,68174060n);
assert.equal(newer.total,3994365n);
const base=15n*2n**24n;
const combined=base+old.total+newer.total;
assert.equal(combined,323826665n);
console.log(JSON.stringify({results,uniform,old,newer,base,combined},(_,v)=>typeof v==="bigint"?v.toString():v,2));
