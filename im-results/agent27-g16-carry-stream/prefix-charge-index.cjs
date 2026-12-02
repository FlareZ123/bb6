'use strict';
// Prefix charge index. Adapted from Agent8's rank-head.cjs normalized-head
// transfer cache. Keep x,b and output count in each transfer, not output
// words between layers. Query any root prefix by descending these DAGs.
const seed0=[25n,18n,75n];
function build(K,{seed=seed0,mass=64n,cap=1000000,maxDepth=10000,log=()=>{}}={}){
 K=BigInt(K);seed=seed.map(BigInt);mass=BigInt(mass);
 if(K<0n||mass<3n||seed.some(u=>u<3n))throw Error('relaxed domain');
 let id=0,transfers=0,peakTails=0;
 function arena(){let cache=new Map();
  function leaf(us){let key='l'+us.join(','),t=cache.get(key);if(!t){if(cache.size>=cap)throw Error('tail cap');t={id:++id,n:BigInt(us.length),sum:us.reduce((a,b)=>a+b,0n),us};cache.set(key,t)}return t}
  function join(l,v,r){if(l.us&&r.us&&l.us.length+r.us.length+2<=64)return leaf([...l.us,v,...r.us]);let key='j'+l.id+','+v+','+r.id,t=cache.get(key);if(!t){if(cache.size>=cap)throw Error('tail cap');t={id:++id,n:l.n+1n+r.n,sum:l.sum+v+r.sum,l,v,r};cache.set(key,t)}return t}
  function word(us){return us.length?{h:us[0],t:leaf(us.slice(1))}:null}
  function cat(a,b){return !a?b:!b?a:{h:a.h,t:join(a.t,b.h,b.t)}}
  function bump(w,d){return !w||!d?w:{h:w.h+d,t:w.t}}
  return {word,cat,bump,size:()=>cache.size}
 }
 const len=w=>w?w.t.n+1n:0n,sum=w=>w?w.h+w.t.sum:0n;
 let a=arena(),r=null,p=a.word([mass]),k=K;
 while(k){if(k&1n)r=a.cat(r,p);k>>=1n;if(k)p=a.cat(p,p)}
 let W=a.cat(a.word(seed),r),layers=[],rows=[];
 while(W){
  if(layers.length>=maxDepth)throw Error('depth cap');
  let out=arena(),count=0,head=W.h;
  function get(t,s){
   let cache=t.cache||(t.cache=new Map()),v=cache.get(s);if(v)return v;
   let y=0n,b=0n,o,c,tree;
   if(t.us){let us=[],inputs=[s,...t.us];for(let u of inputs){let z=y+u,e=z%2n;y=(z-2n+5n*e)/2n;b+=z-y;if(!e){us.push(b);b=0n}}o=out.word(us);c=BigInt(us.length);tree={n:t.n+1n,y,b,c,inputs}}
   else{let l=get(t.l,s),r=get(t.r,l.tree.y+t.v);y=r.tree.y;b=r.tree.c?r.tree.b:l.tree.b+r.tree.b;o=out.cat(l.o,out.bump(r.o,l.tree.b));c=l.tree.c+r.tree.c;tree={n:t.n+1n,y,b,c,l:l.tree,r:r.tree}}
   if(s+t.sum!==y+b+sum(o)||c!==len(o))throw Error('flux/rank');
   v={o,tree};cache.set(s,v);count++;if(count>cap)throw Error('transfer cap');return v
  }
  let t=get(W.t,W.h);layers.push({head,tree:t.tree});W=t.o;transfers+=count;peakTails=Math.max(peakTails,out.size());
  let row={d:layers.length,input:String(t.tree.n),output:String(t.tree.c),nodes:count,tails:out.size()};rows.push(row);log(row);a=out;
 }
 // A node has normalized initial state zero and combined first input s.
 // n=0 at a non-root internal node would lose its true incoming state;
 // our query never recurses into an empty child, only a whole root can
 // have zero input and then the original incoming state really is zero.
 function prefix(t,n){
  if(n===t.n)return t;
  if(n<=0n||n>t.n)throw Error('bad nonempty prefix');
  if(t.inputs){let y=0n,b=0n,c=0n;for(let i=0;i<Number(n);i++){let z=y+t.inputs[i],e=z%2n;y=(z-2n+5n*e)/2n;b+=z-y;if(!e){c++;b=0n}}return {y,b,c}}
  if(n<=t.l.n)return prefix(t.l,n);
  let r=prefix(t.r,n-t.l.n);
  return {y:r.y,b:r.c?r.b:t.l.b+r.b,c:t.l.c+r.c}
 }
 let queries=0;
 function query(k){
  k=BigInt(k);if(k<0n||k>K)throw Error('prefix outside index');
  let n=BigInt(seed.length)+k,A=0n,p=1n,depth=0,hit=null;
  for(let {head,tree} of layers){if(!n)break;if(head===6n&&hit===null)hit=depth;let {y,b,c}=prefix(tree,n);A+=p*(y+2n*b);p<<=1n;depth++;n=c}
  if(n)throw Error('index did not extinguish');
  queries++;return {k,A,depth,hit}
 }
 const offset=mass-2n, value=k=>query(k).A+offset;
 function seek(target){
  target=BigInt(target);let lo=0n,hi=K,L=value(lo),H=value(hi);
  if(target<L)return {kind:'below',k:lo,value:L};
  if(target>H)return {kind:'above',k:hi,value:H};
  if(target===L)return {kind:'hit',k:lo,value:L};
  if(target===H)return {kind:'hit',k:hi,value:H};
  while(hi-lo>1n){let m=(lo+hi)>>1n,v=value(m);if(v===target)return {kind:'hit',k:m,value:v};if(v<target){lo=m;L=v}else{hi=m;H=v}}
  return {kind:'gap',lo,L,hi,H}
 }
 function powers(){let last=value(K),out=[];for(let t=1n,e=0;t<=last;t<<=1n,e++)out.push({exponent:e,...seek(t)});return out}
 return {K,query,seek,powers,rows,stats:()=>({layers:layers.length,transfers,peakTails,totalTails:id,queries})}
}
function direct(w){
 let A=0n,p=1n,depth=0,hit=null,rows=[];
 while(w.length){
  if(w[0]===6n&&hit===null)hit=depth;
  let x=0n,b=0n,o=[];for(let u of w){let z=x+u,e=z%2n;x=(z-2n+5n*e)/2n;b+=z-x;if(!e){o.push(b);b=0n}}
  rows.push({x,b});A+=p*(x+2n*b);p<<=1n;depth++;w=o;
 }
 return {A,depth,hit,rows}
}
function test(){
 let state=12345,rand=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
 let prefixChecks=0,growthChecks=0,unsafePredecessors=0,unsafeLonger=0,targets=0;
 function cmp(seed,mass,K){
  let idx=build(BigInt(K),{seed,mass}),vs=[];
  for(let k=0;k<=K;k++){
   let p=idx.query(BigInt(k)),q=direct(seed.concat(Array(k).fill(mass)));
   if(p.A!==q.A||p.depth!==q.depth||p.hit!==q.hit)throw Error('prefix differential');
   vs.push(q.A+mass-2n);prefixChecks++;
  }
  for(let t=1n;t<=vs[K];t<<=1n){let r=idx.seek(t),j=vs.indexOf(t);
   if(j>=0?(r.kind!=='hit'||r.k!==BigInt(j)):(r.kind==='hit'||(r.kind==='gap'&&!(r.L<t&&t<r.H&&r.hi===r.lo+1n))))throw Error('target differential');
   targets++;
  }
 }
 cmp(seed0,64n,512);cmp([6n],64n,128);
 for(let i=0;i<100;i++){let s=Array.from({length:rand(8)},()=>BigInt(3+rand(100)));cmp(s,BigInt(3+rand(100)),30+rand(40))}
 for(let i=0;i<20000;i++){
  let w=Array.from({length:rand(20)},()=>BigInt(3+rand(1000))),a=BigInt(1+rand(1000)),p=direct(w),q=direct(w.concat([a+2n]));
  if(p.hit!==null)unsafePredecessors++;if(q.hit!==null)unsafeLonger++;
  let B=p.A+a,m=0;while(B%2n===0n){B/=2n;m++}
  let formula=BigInt(m+3)*a+3n*(1n<<BigInt(m));
  for(let j=0;j<=m;j++){let r=p.rows[j]||{x:0n,b:0n};formula+=(1n<<BigInt(j))*(BigInt(m-j+1)*r.x+2n*BigInt(m-j)*r.b)}
  if(2n*(q.A-p.A)!==formula||formula<3n*a+3n)throw Error('charge growth differential');
  growthChecks++
 }
 return {prefixChecks,targets,growthChecks,unsafePredecessors,unsafeLonger}
}
function json(x){return JSON.stringify(x,(_,v)=>typeof v==='bigint'?String(v):v)}
if(require.main===module){
 let k=process.argv[2];if(!k){console.log(json(test()))}else{
 let idx=build(BigInt(k),{log:r=>console.error(json(r)),cap:Number(process.argv[3]||1000000)});
 console.log(json({upper:idx.query(BigInt(k)),targets:idx.powers(),stats:idx.stats()}))
 }
}
module.exports={build,direct,test,json};
