#!/usr/bin/env node
"use strict";

// Exhaust the finite exceptional denominator range in VirtualAperiodicity.md.
// All integer operations are exact as JS Numbers: q<=140000, the largest
// modular multiplication is <q^2<2^35<2^53. No floating-point logarithms.

const MAX=140000;
const assert=(p,m)=>{if(!p)throw new Error(m)};
let allowed=0;
for(let n=0;n<65536;n++){
  const runs=n.toString(2).padStart(16,"0").split("0");
  if(!runs.slice(1,-1).some(s=>s.length%2))allowed++;
}
assert(allowed===4180,"16-bit language count");
assert(2*65536*MAX>21*allowed*(MAX+65536),"denominator cutoff");
assert(2*65536>21*allowed,"cutoff slope");

const spf=new Int32Array(MAX+1);
for(let i=2;i<=MAX;i++)if(!spf[i]){
  spf[i]=i;
  if(i*i<=MAX)for(let j=i*i;j<=MAX;j+=i)if(!spf[j])spf[j]=i;
}
function phi(n){
  let r=n;
  while(n>1){
    const p=spf[n];r=r/p*(p-1);
    while(n%p===0)n/=p;
  }
  return r;
}
function modpow(a,n,q){
  let z=1;
  while(n){
    if(n%2)z=z*a%q;
    a=a*a%q;n=Math.floor(n/2);
  }
  return z;
}
function ord(q){
  let p=phi(q),x=p;
  while(x>1){
    const l=spf[x];
    while(p%l===0&&modpow(2,p/l,q)===1)p/=l;
    while(x%l===0)x/=l;
  }
  return p;
}
function gcd(a,b){while(b){const t=a%b;a=b;b=t}return a}

let candidates=0,orbits=0,evenRunOrbits=0,onesOrbits=0;
const hits=[],samples=[];
for(let q=7;q<=MAX;q+=2){
  if(q%7)continue;
  const p=ord(q);
  if(p%2||2*q>21*p)continue;
  // q | 7S, q does not divide S, S=p+4f, 0<f<p/2.
  const fs=[];
  for(let r=2;r<=20;r+=2){
    if(r%7===0)continue;
    const f=(q*r/7-p)/4;
    if(Number.isInteger(f)&&0<f&&2*f<p)fs.push(f);
  }
  if(!fs.length)continue;
  candidates++;
  const seen=new Uint8Array(q);
  for(let a=1;a<q;a++){
    if(seen[a]||gcd(a,q)!==1)continue;
    orbits++;
    let z=a,ones=0,bad=false,run=0,firstRun=0,zeroSeen=false,steps=0;
    do {
      assert(!seen[z],"unexpected orbit collision");
      seen[z]=1;steps++;
      const t=2*z,b=t>=q?1:0;z=t-b*q;
      if(b){ones++;if(zeroSeen)run++;else firstRun++}
      else{if(zeroSeen&&run%2)bad=true;zeroSeen=true;run=0}
    } while(z!==a);
    assert(steps===p,"multiplicative order mismatch");
    if((run+firstRun)%2)bad=true;
    if(fs.includes(ones/2))onesOrbits++;
    if(!bad){
      evenRunOrbits++;samples.push([q,p,a,ones]);
      if(fs.includes(ones/2))hits.push([q,p,a,ones]);
    }
  }
}
console.log(JSON.stringify({MAX,allowed,candidates,orbits,evenRunOrbits,onesOrbits,hits,samples}));
assert(hits.length===0,"periodic denominator counterexample");
