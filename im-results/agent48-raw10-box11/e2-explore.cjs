'use strict';
// Exact first-hole decomposition and finite certificate discovery for E2/B20,B24.
// A positive result is a recipe, not an accepted Lean proof; all timeouts remain open.
const {trace,ng,far}=require('./e4-replay.cjs'),fs=require('fs'),path=require('path');
const b=Number(process.argv[2]);if(![20,24].includes(b))throw Error('wrong branch');
const root=[8,25,11,b,17,13,11,25,2,25,25,25],stack=[root],counts={},mass={},hard=[],recipes=[],unknown=[];
let max=0;
function bump(o,k,n=1){o[k]=(o[k]||0)+n}
function firstHole(p,lim){
  const a=new Uint8Array(2*lim+3);let i=lim+1,q=0;
  for(let n=0;n<=lim;n++){
    let v=p[2*q+a[i]];
    if(v===0)return ['halt',n];
    if(v===25)return p.filter(x=>x===25).length===1&&!p.includes(0)?['last',n]:null;
    v--;a[i]=(v>>1)&1;q=v>>2;i+=(v&1)?1:-1;
  }
  return null;
}
while(stack.length){
  let p=stack.pop(),w=trace(p),t=w[0];bump(counts,t);
  if(t==='split'){for(let i=24;i>=0;i--){let a=p.slice();a[w[1]]=i;stack.push(a)}}
  else {bump(mass,t,25**p.filter(x=>x===25).length);if(t==='open')hard.push(p);else if(t==='halt'||t==='last')max=Math.max(max,w[1]);}
}
if(Object.values(mass).reduce((a,b)=>a+b,0)!==25**5)throw Error('partition mass');
let pending=[];
for(const p of hard){
  let w=null;
  for(let k=2;k<=12;k++)if(ng(p,k,k,1,10000)){w=['ngram',k];break}
  if(w)recipes.push([p,w]);else pending.push(p)
}
console.log('partition',counts,'unresolved after ngrams',pending.length);
const rev=p=>p.map(x=>x===0||x===25?x:((x-1)^1)+1);
let start=Date.now();
for(let i=0;i<pending.length;i++){
  const p=pending[i];
  if(Date.now()-start>420000){unknown.push(...pending.slice(i));break}
  let w=firstHole(p,10000);
  if(w)max=Math.max(max,w[1]);else{
    // Test small sparse block signatures first, with independent closure checks.
    outer: for(const [k,c,m,d] of [[2,2,1,2],[2,2,4,2],[2,2,2,3],[3,2,1,2],[3,2,2,3],[4,2,1,2],[4,2,2,3],[2,3,2,2],[2,1,4,5],[2,1,3,5],[3,1,3,5],[5,2,1,2],[6,2,1,2]]){
      for(const r of [false,true])if(far(r?rev(p):p,k,c,m,d,10000)){w=['far',k,c,m,d,r];break outer}
    }
    if(!w){let v=firstHole(p,100000);if(v){w=v;max=Math.max(max,w[1])}}
  }
  if(w)recipes.push([p,w]);else unknown.push(p);
  if(i%100===0)console.log('finite discovery',i,pending.length,'unknown',unknown.length);
}
if(recipes.length+unknown.length!==hard.length)throw Error('inventory size');
const rc={};for(const [,w] of recipes)bump(rc,w[0]);
const out={root,counts,mass,recipes,unknown,max,recipeCounts:rc};
fs.writeFileSync(path.join(__dirname,'e2b'+b+'-candidate.json'),JSON.stringify(out)+'\n');
console.log('candidate inventory',b,rc,'remaining',unknown.length,'max',max);
