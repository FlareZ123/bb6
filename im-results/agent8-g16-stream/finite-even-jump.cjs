'use strict';

// Exact finite G16 mass-word decision with maximal all-even jumps.
function assertGood(w) {
  if (!Array.isArray(w) || w.some((u,i)=>typeof u!=="bigint" || u<(i===0?5n:6n))) throw Error("not a good mass word");
}

function v2Positive(a) {
  if (a<=0n) throw Error("positive argument required");
  return (a&(-a)).toString(2).length-1;
}

function massNext(w) {
  let x=0n,p=0n,out=[];
  for(const u of w){
    const z=x+u,e=z&1n,y=(z-2n+5n*e)/2n;
    p+=z-y; x=y;
    if(e===0n){out.push(p);p=0n;}
  }
  return out;
}

function evenImage(a,k) {
  if(!Number.isSafeInteger(k)||k<0) throw Error("invalid jump");
  if(k===0)return a.slice();
  const K=BigInt(k),c=[1n],b=[];
  for(let h=1;h<a.length;h++)c.push(c[h-1]*(K+BigInt(h)-1n)/BigInt(h));
  for(let j=0;j<a.length;j++){
    let n=0n;
    for(let h=0;h<=j;h++) n+=(c[h]*a[j-h])<<BigInt(j-h);
    const shift=K+BigInt(j),z=n>>shift;
    if((z<<shift)!==n)return null;
    b.push(z);
  }
  return b;
}

function decideFinite(w) {
  assertGood(w);w=w.slice();
  let depth=0n,mixed=0,jumps=0,probes=0;
  while(w.length){
    const h=w[0]-2n;
    if((h&(h-1n))===0n) return {safe:false,firstHitDepth:depth+BigInt(v2Positive(h)-2),emptyDepth:null,mixed,jumps,probes};
    let lo=0,hi=v2Positive(h)+1, best=w.map(u=>u-2n), a=best;
    while(lo+1<hi){
      const k=lo+Math.floor((hi-lo)/2),b=evenImage(a,k);
      probes++;
      if(b!==null){lo=k;best=b;}else hi=k;
    }
    if(lo>0){w=best.map(u=>u+2n);depth+=BigInt(lo);jumps++;assertGood(w);}
    const old=w.length;
    w=massNext(w);depth++;mixed++;
    if(w.length>=old)throw Error("maximal jump failed");
    assertGood(w);
  }
  return {safe:true,firstHitDepth:null,emptyDepth:depth,mixed,jumps,probes};
}

function reference(w){
  let depth=0n;
  while(w.length){
    if(w[0]===6n)return {safe:false,firstHitDepth:depth,emptyDepth:null};
    w=massNext(w);depth++;
  }
  return {safe:true,firstHitDepth:null,emptyDepth:depth};
}

function tests(){
  let total=0,even=0;
  function check(w){
    const x=decideFinite(w),y=reference(w);
    if(x.safe!==y.safe||x.firstHitDepth!==y.firstHitDepth||x.emptyDepth!==y.emptyDepth)throw Error("mismatch "+w);
    if(x.mixed>w.length)throw Error("too many mixed levels");
    total++;
  }
  function visit(w,n){
    check(w);
    if(n===0)return;
    for(let u=w.length?6n:5n;u<=12n;u++)visit(w.concat(u),n-1);
  }
  visit([],5);
  let seed=123456789;
  function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
  for(let i=0;i<2000;i++){
    const w=Array.from({length:1+rnd(12)},(_,j)=>BigInt(6+rnd(10000)-(j===0?1:0)));
    check(w);
    let b=w.slice(),all=true,k=rnd(15);
    for(let j=0;j<k;j++){const c=massNext(b);if(c.length!==b.length){all=false;break;}b=c;}
    const r=evenImage(w.map(x=>x-2n),k);
    if((r!==null)!==all||(all&&r.some((x,j)=>x+2n!==b[j])))throw Error("evenImage mismatch "+w);
    even++;
  }
  const N=100000,shift=BigInt(N),b1=3n,b2=3n*shift+7n;
  const w=[(b1<<shift)+2n,((b2<<shift)-shift*(b1<<(shift-1n)))+2n];
  const b=evenImage(w.map(x=>x-2n),N);
  if(!b||b[0]!==b1||b[1]!==b2||evenImage(w.map(x=>x-2n),N+1)!==null)throw Error("long exact jump failed");
  const x=decideFinite(w),y=reference([b1+2n,b2+2n]);
  if(x.safe!==y.safe||x.firstHitDepth!==(y.firstHitDepth===null?null:shift+y.firstHitDepth)||x.emptyDepth!==(y.emptyDepth===null?null:shift+y.emptyDepth))throw Error("long jump decision mismatch");
  return {directComparisons:total,evenBlockComparisons:even,longBlock:N,longProbes:x.probes,longMixed:x.mixed,longJumpBlocks:x.jumps,longSafe:x.safe,longEnd:String(x.firstHitDepth??x.emptyDepth)};
}

module.exports={massNext,evenImage,decideFinite};
if(require.main===module) console.log(JSON.stringify(tests()));
