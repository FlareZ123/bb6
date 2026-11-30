#!/usr/bin/env node
"use strict";
// Exact finite FarOne exclusion via affine dyadic rays; no astronomical counters.
// Every arithmetic operation is exact for 0 <= lo < hi <= 2**38, cap <= 1024.
function congruence(a,b,m) {
  let g=1;
  while(g<m && b%(2*g)===0) g*=2;
  if(a%g!==0) return null;
  const q=m/g;
  for(let t=0;t<q;t++) if((a+b*t)%m===0) return [t,q];
  throw Error("unreachable linear congruence");
}
function sieve(lo,hi,cap=256,s=0) {
  if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||
     lo<0||lo>=hi||hi>2**38||!Number.isInteger(cap)||cap<1||cap>1024||!Number.isSafeInteger(s)||s<0||s>2**38)
    throw Error("bad interval or cap");
  let nodes=0, leaves=0, singletonNodes=0, maxP=0, maxK=lo,
      maxWitness="", fail=null;
  const path=[];
  const start=Date.now();
  // All k=r+M*t in interval have the exact prefix path; x,y are affine in t.
  function dfs(r,M,x,b,y,d,p) {
    if(fail) return;
    nodes++;
    if((x%2)&&(y%2)) throw Error("phase invariant");
    if(p>maxP) {maxP=p;maxK=r;maxWitness=path.join("");}
    if(p>=24*r+18) {fail={kind:"crossing",k:r,p,w:path.join("")};return;}
    if(p>cap) {fail={kind:"inconclusive-depth-cap",k:r,p,w:path.join("")};return;}
    // A ray with one integer representative needs no further symbolic slope.
    if(M>=hi-r) {singletonNodes++;b=d=0;M=hi;}
    let live=0;
    const h=congruence(y,d,p%2?4:2);
    if(h) {
      const [t,q]=h, R=r+M*t;
      if(R<hi) {
        live++;
        const a=x+b*t,c=y+d*t,B=b*q,D=d*q;
        path.push("H");
        dfs(R,M*q,a+c/2+7,B+D/2,c/2,D/2,p+1);
        path.pop();
      }
    }
    const f=congruence(x,b,p%2?4:8);
    if(f&&!fail) {
      const [t,q]=f,R=r+M*t;
      if(R<hi) {
        live++;
        const a=x+b*t,c=y+d*t,B=b*q,D=d*q;
        path.push("F");
        dfs(R,M*q,a/4,B/4,c+3*a/4+42,D+3*B/4,p+2);
        path.pop();
      }
    }
    if(!live) leaves++;
  }
  dfs(lo,1,42*lo+44,42,126*lo+146+14*s,126,0);
  return {lo,hi,cap,s,nodes,leaves,singletonNodes,maxP,maxK,maxWitness,fail,ms:Date.now()-start};
}
// Independent explicit-coordinate evaluator; intended for small regression intervals.
function direct(k,s=0) {
  const todo=[[42*k+44,126*k+146+14*s,0]],seen=new Set();
  let maxP=0;
  while(todo.length) {
    const [x,y,p]=todo.pop();
    if(x%2&&y%2) continue;
    const key=x+","+y+","+p;
    if(seen.has(key))continue;
    seen.add(key);
    maxP=Math.max(maxP,p);
    if(p>=24*k+18)return {crossing:true,maxP};
    if(y%2===0)todo.push([x+y/2+7,y/2,p+1]);
    if(x%4===0)todo.push([x/4,y+3*x/4+42,p+2]);
  }
  return {crossing:false,maxP};
}
module.exports={sieve,direct};
if(require.main===module) {
  if(process.argv[2]==="--test") {
    let maxP=0;
    for(let k=0;k<10000;k++) {
      const d=direct(k),s=sieve(k,k+1);
      if(d.crossing!==(s.fail?.kind==="crossing")||d.maxP!==s.maxP)throw Error("mismatch "+k);
      maxP=Math.max(maxP,d.maxP);
    }
    const joint=sieve(0,10000);
    if(joint.fail||joint.maxP!==maxP)throw Error("joint mismatch");
    console.log(JSON.stringify({test:"10000 singletons plus joint interval",maxP,joint}));
  } else {
    const lo=Number(process.argv[2]??0),hi=Number(process.argv[3]??2**32);
    const r=sieve(lo,hi,256,Number(process.argv[4]??0));
    console.log(JSON.stringify(r));
    if(r.fail)process.exitCode=1;
  }
}
