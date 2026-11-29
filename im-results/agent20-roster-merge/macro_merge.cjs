'use strict';
const fs=require('node:fs');
const assert=require('node:assert/strict');
const pending=new Set([24,104,170,208,247,272,336,378,485]);
const bits=Array.from({length:36},(_,i)=>1n<<BigInt(i));
/** @param {string} s @param {number} flip */
function parse(s,flip=0){return s.replace(/_/g,'').match(/.{3}/g).map(x=>x==='---'?-1:(+x[0])*12+((Number(x[1]==='R')^flip)*6)+x.charCodeAt(2)-65)}
/** @param {string} literal */
function delay(literal){
 const t=parse(literal);let max=0;
 for(let q=0;q<6;q++){let x=q,n=0,seen=new Set();while(x!==0&&!seen.has(x)&&t[2*x]>=0&&t[2*x]<12){seen.add(x);x=t[2*x]%6;n++}if(x===0)max=Math.max(max,n)}
 return max
}
/** Trace in a fixed known window; the first unknown read stops this local trace.
 * @param {number[]} t @param {number} q @param {number} mask @param {number} r @param {number} k */
function trace(t,q,mask,r,k){
 const W=2*r+1;let h=r,live=[],halt=0;
 for(let i=1;i<=k;i++){
  if(h<0||h>=W)break;const e=t[2*q+((mask>>h)&1)];if(e<0){halt=i;break}
  if(e>=12)mask|=1<<h;else mask&=~(1<<h);h+=e%12>=6?1:-1;q=e%6;
  live.push({key:mask*(W+2)+h+1,q,n:i})
 }
 return {live,halt}
}
/** Greatest relation supported by the bounded local search.
 * @param {number[]} t @param {number[]} u @param {number} r @param {number} k @param {number} ratio */
function relation(t,u,r,k,ratio=Infinity){
 const W=2*r+1,N=1<<W,tests=Array.from({length:36},()=>[]),alive=Array(36).fill(true);
 for(let mask=0;mask<N;mask++){
  const a=Array.from({length:6},(_,q)=>trace(t,q,mask,r,k)),b=Array.from({length:6},(_,q)=>trace(u,q,mask,r,k));
  for(let p=0;p<36;p++){
   if(!alive[p])continue;const x=a[Math.floor(p/6)],y=b[p%6];
   if(x.halt&&y.halt&&x.halt<=ratio*y.halt){tests[p].push(null);continue}
   let set=0n;for(const l of x.live)for(const rr of y.live)if(l.key===rr.key&&l.n<=ratio*rr.n)set|=bits[6*l.q+rr.q];
   if(set===0n){alive[p]=false;tests[p]=[];}else tests[p].push(set);
  }
 }
 let R=0n;for(let p=0;p<36;p++)if(alive[p])R|=bits[p];
 let changed=true;while(changed){changed=false;for(let p=0;p<36;p++)if((R&bits[p])&&tests[p].some(x=>x!==null&&(x&R)===0n)){R^=bits[p];changed=true}}
 return R
}
/** @param {number[]} t @param {number} q @param {bigint} l @param {bigint} r */
function step(t,q,l,r){const e=t[2*q+Number(r&1n)];if(e<0)return null;const w=BigInt(Math.floor(e/12));return e%12>=6?[e%6,(l<<1n)|w,r>>1n]:[e%6,l>>1n,((r>>1n)<<2n)|(w<<1n)|(l&1n)]}
/** Exact normalized tape equality with a state pair in R.
 * @param {number[]} t @param {number[]} u @param {bigint} R @param {number} horizon @param {number} margin */
function rootMerge(t,u,R,horizon=1000,margin=Infinity){
 const seen=new Map();let q=0,l=0n,r=0n;
 for(let i=0;i<=horizon;i++){const key=l.toString(16)+','+r.toString(16);let a=seen.get(key);if(!a){a=Array(6).fill(-1);seen.set(key,a)}if(a[q]<0)a[q]=i;const x=step(t,q,l,r);if(!x)break;[q,l,r]=x}
 q=0;l=0n;r=0n;
 for(let j=0;j<=horizon;j++){const a=seen.get(l.toString(16)+','+r.toString(16));if(a)for(let p=0;p<6;p++)if(a[p]>=0&&a[p]<=j+margin&&(R&bits[6*p+q]))return {a:a[p],b:j,q1:p,q2:q,left:l.toString(16),right:r.toString(16)};const x=step(u,q,l,r);if(!x)break;[q,l,r]=x}
 return null
}
/** A second local simulator using an actual array and no packed trace keys.
 * @param {number[]} t @param {number} q @param {number} mask @param {number} r @param {number} n */
function replayLocal(t,q,mask,r,n){
 const cells=Array.from({length:2*r+1},(_,i)=>Boolean(mask&(1<<i)));let h=r;
 for(let i=1;i<=n;i++){assert(h>=0&&h<cells.length);const e=t[2*q+Number(cells[h])];if(e<0){assert.equal(i,n);return null}cells[h]=e>=12;h+=e%12>=6?1:-1;q=e%6}
 return {q,h,cells}
}
/** Independent absolute-tape root replay.
 * @param {number[]} t @param {number} n */
function replayRoot(t,n){
 const ones=new Set();let h=0,q=0;
 for(let i=0;i<n;i++){const e=t[2*q+Number(ones.has(h))];assert(e>=0);if(e>=12)ones.add(h);else ones.delete(h);h+=e%12>=6?1:-1;q=e%6}
 let l=0n,r=0n;for(const x of ones){if(x<h)l|=1n<<BigInt(h-1-x);else r|=1n<<BigInt(x-h)}
 return {q,left:l.toString(16),right:r.toString(16)}
}
/** Materialize every local choice and replay it independently.
 * @param {number[]} t @param {number[]} u @param {bigint} R @param {number} r @param {number} k @param {number} ratio */
function certify(t,u,R,r,k,ratio){
 const rules=[];
 for(let p=0;p<36;p++)if(R&bits[p]){
  const row=[];
  for(let mask=0;mask<1<<(2*r+1);mask++){
   const x=trace(t,Math.floor(p/6),mask,r,k),y=trace(u,p%6,mask,r,k);let pair=null;
   if(x.halt&&y.halt&&x.halt<=ratio*y.halt)pair=[x.halt,y.halt];
   for(const a of x.live)for(const b of y.live)if(a.key===b.key&&a.n<=ratio*b.n&&(R&bits[6*a.q+b.q])&&(!pair||a.n+b.n<pair[0]+pair[1]))pair=[a.n,b.n];
   assert(pair);const [a,b]=pair;assert(a>0&&b>0&&a<=ratio*b);
   const v=replayLocal(t,Math.floor(p/6),mask,r,a),w=replayLocal(u,p%6,mask,r,b);
   if(v===null||w===null)assert(v===null&&w===null);else{assert.equal(v.h,w.h);assert.deepEqual(v.cells,w.cells);assert(R&bits[6*v.q+w.q])}
   row.push(a*32+b);
  }
  rules.push({pair:p,costs:row});
 }
 return rules
}
/** @param {number} group @param {{s:string,j:number}} a @param {{s:string,j:number}} b @param {number} fa @param {number} fb @param {number} radius @param {number} k @param {number} ratio */
function tryPair(group,a,b,fa,fb,radius,k,ratio){
 const t=parse(a.s,fa),u=parse(b.s,fb),R=relation(t,u,radius,k,ratio);if(!R)return null;
 const da=delay(a.s),db=delay(b.s);
 const merge=rootMerge(t,u,R,1000,ratio===1?db-da:Infinity);if(!merge)return null;
 assert.deepEqual(replayRoot(t,merge.a),{q:merge.q1,left:merge.left,right:merge.right});
 assert.deepEqual(replayRoot(u,merge.b),{q:merge.q2,left:merge.left,right:merge.right});
 return {group,from:a.j,to:b.j,first:a.s,second:b.s,flip1:fa,flip2:fb,radius,limit:k,ratio:ratio===1?1:null,delay1:da,delay2:db,merge,R:R.toString(16),rules:certify(t,u,R,radius,k,ratio)}
}
/** @param {string} roster @param {{components:any[]}} weights @param {number} lo @param {number} hi */
function generate(roster,weights,lo=1,hi=515){
 const groups=roster.trim().split(/\r?\n\s*\r?\n/).map(x=>x.trim().split(/\r?\n/).map(x=>x.trim()));
 assert.equal(groups.length,515);assert.equal(groups.flat().length,1094);
 const removed=new Map();for(const w of weights.components){if(!removed.has(w.group))removed.set(w.group,new Set());for(const i of w.indices)if(i!==w.dominator)removed.get(w.group).add(i)}
 let equiv=[],dom=[],initial=0,remainingEq=0,attempts=0,remainingBound=0;
 for(let i=lo-1;i<hi;i++){
  const group=i+1;if(pending.has(group))continue;
  const reps=groups[i].map((s,j)=>({s,j})).filter(x=>!removed.get(group)?.has(x.j));
  initial+=reps.length;const roots=[];
  for(const a of reps){let found=false;
   for(const [radius,k] of [[2,16],[3,24]]){
    for(const b of roots){
     for(let flip=0;flip<2;flip++){
      attempts++;const e=tryPair(group,a,b,0,flip,radius,k,Infinity);
      if(!e)continue;
      equiv.push(e);found=true;
      // Each direction separately, because the relation and root witness may differ.
      const f=tryPair(group,a,b,0,flip,radius,k,1);
      if(f)dom.push(f);
      const g=tryPair(group,b,a,flip,0,radius,k,1);
      if(g)dom.push(g);
      break;
     }
     if(found)break;
    }
    if(found)break;
   }
   if(!found)roots.push(a)
  }
  remainingEq+=roots.length;
  // A directed path gives a weighted bound transfer. Keep one sink per SCC.
  const adj=new Map(reps.map(x=>[x.j,[]]));for(const e of dom.filter(x=>x.group===group))adj.get(e.from).push(e.to);
  const reach=(s,t)=>{const seen=new Set([s]),stack=[s];while(stack.length){const x=stack.pop();if(x===t)return true;for(const y of adj.get(x))if(!seen.has(y)){seen.add(y);stack.push(y)}}return false};
  const keep=reps.filter(x=>!reps.some(y=>x.j!==y.j&&reach(x.j,y.j)&&(!reach(y.j,x.j)||y.j<x.j)));
  remainingBound+=keep.length;
 }
 return {range:[lo,hi],initial,remainingEq,remainingBound,attempts,equiv,dom}
}
module.exports={parse,delay,trace,relation,step,rootMerge,replayLocal,replayRoot,certify,tryPair,generate};
if(require.main===module){
 const base='im-results/agent20-roster-merge/';
 const result=generate(fs.readFileSync('resources/11-29-2026-BB6_holdouts_1094_eqv_515.txt','utf8'),JSON.parse(fs.readFileSync(base+'weighted.json','utf8')),Number(process.argv[2]||1),Number(process.argv[3]||515));
 fs.writeFileSync(process.argv[4]||'macro-merges.json',JSON.stringify(result)+'\n');
 const {equiv,dom,...stats}=result;console.log({...stats,equivalenceEdges:equiv.length,dominanceEdges:dom.length});
}
