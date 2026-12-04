// H023 arbitrary-left-frame memoization and recurrence search.
// Node >=18, exact BigInt edge runs; no expanded tape in the main evaluator.
"use strict";
const {Guard,Word,goodShape}=require('./rle_return.js');
const {u,fast}=require('./arithmetic_return.js');
const {tryReuse}=require('./prefix_return.js');
const assert=(p,m)=>{if(!p)throw Error(m)};
const min=(a,b)=>a<b?a:b;
function key(w){return w.b+"/"+w.d+"/"+w.n.join(",")}
// Longest common prefix of infinite zero-extended cell rays; null = equal.
// Equal initial bits and k equal XOR edges imply k+1 equal cells.
function lcp(x,y){
 if(x.b!==y.b)return 0n;
 let i=0,j=0,a=x.d,b=y.d,p=x.n[0]??null,q=y.n[0]??null,n=0n;
 while(true){
  if(p===null)a=0;if(q===null)b=0;
  if(a!==b)return n+1n;
  if(p===null&&q===null)return null;
  let k=p===null?q:q===null?p:min(p,q);n+=k;
  if(p!==null){p-=k;if(p===0n){p=x.n[++i]??null;a^=1}}
  if(q!==null){q-=k;if(q===0n){q=y.n[++j]??null;b^=1}}
 }
}
function prefixBlocks(w,n){
 assert(n>=0n,"negative prefix");
 let b=w.b,d=w.d,out=[];
 for(let k of w.n){
  if(!n)break;
  let h=min(k,n);out.push([b,d,h]);
  b^=d&&Number(h&1n);d^=1;n-=h;
 }
 if(n){assert(b===0,"nonblank implicit suffix");out.push([0,0,n])}
 return out;
}
function prependPrefix(g,target,w,n){
 let blocks=prefixBlocks(w,n);
 for(let i=blocks.length-1;i>=0;i--)target.prepend(g,...blocks[i]);
 return target;
}
function tracked(w){
 let d=0n,low=0n,need=0n,dp=w.drop.bind(w),pp=w.prepend.bind(w);
 w.drop=function(g,k){d-=k;low=min(low,d);if(-d>need)need=-d;return dp(g,k)};
 w.prepend=function(g,b,e,k){d+=k;return pp(g,b,e,k)};
 w.stats=()=>({d,need});
 w.resetLow=()=>{low=d};
 w.low=()=>low;
 w.shift=function(g,delta,req){
  low=min(low,d-req);if(req-d>need)need=req-d;
  return delta<0n?w.drop(g,-delta):w.prepend(g,0,0,delta);
 };
 return w;
}
// Online sparse range-minimum table, row i stores blocks ending at i.
class Envelopes{
 constructor(){this.rows=[]}
 push(v){
  let i=this.rows.length,row=[v];
  for(let k=1;2**k<=i+1;k++)row.push(min(row[k-1],this.rows[i-2**(k-1)][k-1]));
  this.rows.push(row);
 }
 get(i,j){
  assert(i<=j,"empty envelope");
  let k=Math.floor(Math.log2(j-i+1));
  return min(this.rows[i+2**k-1][k],this.rows[j][k]);
 }
 last(start,end,threshold){
  let lo=start,hi=end+1;
  while(lo+1<hi){
   let m=Math.floor((lo+hi)/2);
   if(this.get(start,m-1)>=threshold)lo=m;else hi=m;
  }
  return lo;
 }
}
function candidates(group,cap){
 if(!cap||group.length<=cap)return group;
 // Fixed earliest and latest samples plus geometrically spaced older entries.
 let s=new Set(),p=Math.floor(cap/3);
 for(let i=0;i<p;i++){s.add(group[i]);s.add(group[group.length-1-i])}
 for(let k=1;k<=p;k++)s.add(group[Math.floor((group.length-1)*k/(p+1))]);
 return [...s];
}
function memo(max=20000,opt={}){
 let g=new Guard(),l=tracked(new Word()),r=u(g,1n,8n),a=0,t=0n,cache=[],hits=0,
  groups=new Map(),records=[],env=new Envelopes(),comparisons=0,reused=0,logical=0n,
  best=null,frame=null,checkCount=0,checkedReuse=0,pc=opt.ref?[3,0,0n,opt.ref.U(1n,8n)]:null,pt=0n;
 let started=Date.now(),i=0;
 for(;i<max;i++){
  if(a===null)return {halt:t+18n,i,t,comparisons,hits,reused,logical,best,checkCount,checkedReuse};
  let s=l.stats(),cur={i,d:s.d,t,l:l.clone(),a,r:r.clone(),logical};
  records.push(cur);
  if(pc&&t<=BigInt(opt.checkLimit||1000000)){
   while(pt<t){pc=opt.ref.move(pc);assert(pc,"reference halted before memo");pt++}
   assert(pc[0]===3&&pc[1]===a&&pc[2]===l.int()&&pc[3]===r.int(),"primitive boundary mismatch "+i);checkCount++;
  }else pc=null;
  let k=a+"|"+key(r),group=groups.get(k)??[],reuse=null;
  for(let j of candidates(group,opt.cap===undefined?96:opt.cap)){
   let old=records[j],z=lcp(old.l,l);comparisons++;
   if(z===null){frame={start:j,end:i,n:0n,m:0n,t:t-old.t,exact:true};break}
   if(s.d>=old.d){
    let n=old.d-env.get(j,i-1);if(n<0n)n=0n;
    if(z>=n){frame={start:j,end:i,n,m:n+s.d-old.d,t:t-old.t,exact:false};break}
    if(n>0n&&z>0n){let score=z*1000000000n/n;if(!best||score>best.score)
      best={score,start:j,end:i,z,n,drift:s.d-old.d,right:k}}
   }
   if(opt.audit)continue;
   let end=env.last(j,i,old.d-z);
   if(end<j+2)continue;
   let duration=records[end].t-old.t;
   if(!reuse||duration>reuse.duration){
    let n=old.d-env.get(j,end-1);if(n<0n)n=0n;
    let m=n+records[end].d-old.d;
    assert(m>=0n&&n<=z,"invalid reuse envelope");
    reuse={j,end,n,m,duration};
   }
  }
  if(frame){frame.entry=records[frame.start].t+18n;frame.input=records[frame.start];frame.output=cur;break}
  group.push(i);groups.set(k,group);
  let sh=goodShape(g,l,a,r);
  if(sh&&t>0n&&(!cache.length||cache.at(-1).t!==t))cache.push({sh,t,...s});
  l.resetLow();
  if(reuse){
   let end=records[reuse.end],old=records[reuse.j];
   l.drop(g,reuse.n);prependPrefix(g,l,end.l,reuse.m);
   a=end.a;r=end.r.clone();t+=reuse.duration;
   logical+=end.logical-old.logical;reused++;
   if(pc&&t<=BigInt(opt.checkLimit||1000000))checkedReuse++;
  }else{
   let o=tryReuse(g,l,a,r,cache);
   if(o)hits++;else o=fast(g,l,a,r);
   assert(o[0]===l,"left object replaced");
   [,a,r]=o;t+=o[3];logical++;
  }
  env.push(l.low());
  if(opt.ms&&i%100===0&&Date.now()-started>opt.ms){i++;break}
 }
 return {i,t,comparisons,hits,reused,logical,best,frame,checkCount,checkedReuse,
  keys:groups.size,state:{l:l.clone(),a,r:r.clone(),...l.stats()}};
}
function checks(ref){
 let g=new Guard(),lc=0,patch=0;
 for(let a=0n;a<128n;a++)for(let b=0n;b<128n;b++){
  let x=Word.fromInt(a),y=Word.fromInt(b),d=a^b,n=d===0n?null:BigInt((d&-d).toString(2).length-1);
  assert(lcp(x,y)===n,"lcp");lc++;
  for(let h of [0n,1n,3n,7n,12n]){
   let z=prependPrefix(g,y.clone(),x,h);
   assert(z.int()===((b<<h)|(a&((1n<<h)-1n))),"prefix patch");patch++;
  }
 }
 let run=memo(4000,{ref,checkLimit:1000000});
 return {lc,patch,run};
}
function stringify(x){return JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v,2)}
module.exports={lcp,prefixBlocks,prependPrefix,Envelopes,memo,checks};
if(require.main===module){
 let mode=process.argv[2]||"memo",n=Number(process.argv[3]||20000);
 let o=mode==="check"?checks(require('./counter_return.js')):
  memo(n,{audit:mode==="audit",cap:mode==="audit"?0:96,ms:Number(process.argv[4]||0)});
 console.log(stringify(o));
}
