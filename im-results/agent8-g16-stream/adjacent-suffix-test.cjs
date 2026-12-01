"use strict";
const assert=require("node:assert/strict");
const {createAdjacentG16}=require("./adjacent-suffix.cjs");
const {createAdaptiveG16}=require("./adaptive-suffix.cjs");
const json=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
let seed=123456789;
function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
function direct(xs,x){
  const out=[];
  for(const [s,t] of xs){
    const r=x+s,odd=r%2n===1n,y=(r+(odd?9n:4n))/2n;
    out.push([t,!odd,x+s+6n-y]);x=y;
  }
  return {end:x,out};
}
function normalized(raw){
  let t=0n,m=0n,leaves=[];
  for(const [dt,active,mass] of raw){t+=dt;m+=mass;
    if(active){leaves.push([m-6n,t]);t=0n;m=0n;}
  }
  return {leaves,t,m};
}
let cases=0,splices=0,edits=0;
for(let i=0;i<200;i++){
  const g=createAdjacentG16(),xs=Array.from({length:15+rnd(180)},()=>[BigInt(rnd(300)),BigInt(1+rnd(10))]);
  const w=g.list(xs),ctx=g.prepare(1024n);
  for(let j=0;j<20;j++){
    const x=BigInt(3+rnd(1022)),a=ctx.query(w,x),b=direct(xs,x);
    assert.equal(a.end,b.end);
    assert.deepEqual(g.rawLeaves(a.out),b.out);
    const n=g.normalize(a.out),d=normalized(b.out);
    assert.deepEqual(g.firstLeaves(n.g,100000).map(u=>[u.s,u.time]),d.leaves);
    assert.equal(n.tailTime,d.t);assert.equal(n.tailMass,d.m);
    cases++;
  }
  splices+=g.metrics().splices;edits+=g.metrics().adjacentSplices;
}
// A stable adjacent pair x=5 and x=10 under s=1: lower even forever,
// upper odd forever. Each output signal carries mass 7.
{
  const g=createAdjacentG16();
  let w=g.leaf(1n,3n);
  for(let i=0;i<80;i++)w=g.cat(w,w);
  const c=g.prepare(32n),lo=c.query(w,5n),hi=c.query(w,10n);
  assert.equal(lo.end,5n);assert.equal(hi.end,10n);
  assert.equal(lo.out.active,2n**80n);assert.equal(hi.out.active,0n);
  assert.equal(hi.out.mass,7n*2n**80n);
  const h=g.normalize(hi.out);
  assert.equal(h.g.n,0n);assert.equal(h.tailTime,3n*2n**80n);
  assert.equal(h.tailMass,7n*2n**80n);
  // One phase with s=0 merges the pair after the long homogeneous run.
  const v=g.cat(w,g.cat(g.leaf(0n,2n),g.leaf(9n,4n)));
  const l=c.query(v,5n),r=c.query(v,10n);
  assert.equal(l.end,r.end);
  assert.equal(r.out.mass,l.out.mass+5n);
  assert.equal(r.out.active,l.out.active-2n**80n+1n);
  assert(g.metrics().adjacentSplices>0);
  console.log("synthetic 2^80",json(g.metrics()));
}
// Independent direct raw edit comparisons, including both directions.
for(let i=0;i<300;i++){
  const g=createAdjacentG16(),xs=Array.from({length:1+rnd(80)},()=>[BigInt(rnd(100)),BigInt(1+rnd(7))]);
  const x=BigInt(3+rnd(500)),a=direct(xs,x),b=direct(xs,x+5n);
  function pack(z){return z.reduce((r,[t,c,m])=>g.rawCat(r,g.rawLeaf(t,c,m)),g.emptyR);}
  const up=g.editAdjacent(pack(a.out),1),dn=g.editAdjacent(pack(b.out),-1);
  assert.deepEqual(g.rawLeaves(up.out),b.out);assert.deepEqual(g.rawLeaves(dn.out),a.out);
  assert.equal(b.end,a.end+(up.gap?5n:0n));
  assert.equal(a.end,b.end-(dn.gap?5n:0n));
}
console.log("random comparisons",json({cases,splices,edits,seed}));
assert(splices>0); // Adjacent splices need not arise in every random sample.
// Benchmark the same known prefix, not a new orbit-depth claim.
const cap=500000;
function bench(factory){
  let events=[],error=null;const g=factory({maxNodes:cap}),start=Date.now();
  try{g.solve(20,r=>events.push(r));}catch(e){if(e.message!=="grammar node cap")throw e;error=e.message;}
  return {events,elapsed:Date.now()-start,error,metrics:g.metrics()};
}
const a=bench(createAdaptiveG16),b=bench(createAdjacentG16);
const fields=["i","t","P","m","v","odd","hit","period","periodCarries","prefixCarries"];
assert(a.events.length>=10&&b.events.length>=10);
for(let i=0;i<Math.min(a.events.length,b.events.length);i++)
  for(let f of fields)assert.equal(a.events[i][f],b.events[i][f],f+" event "+i);
console.log("adaptive",json({events:a.events.length,elapsed:a.elapsed,error:a.error,metrics:a.metrics,last:a.events.at(-1)}));
console.log("adjacent",json({events:b.events.length,elapsed:b.elapsed,error:b.error,metrics:b.metrics,last:b.events.at(-1)}));
