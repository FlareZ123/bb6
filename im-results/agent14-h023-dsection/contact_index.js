// H023: exact first-contact intervals and arbitrary alternating-tail transfer.
// Uses the same reflected conventions as frontier_b.js and the source lemmas
// in FirstContactTransfer.lean. No all-time blank verdict is assumed.
"use strict";
const {Guard,Word,goodShape}=require('./rle_return.js');
const {u,fast,parse,es,oddDrain}=require('./arithmetic_return.js');
const {track,tryReuse}=require('./prefix_return.js');
const {Frontier,candidates}=require('./frontier_b.js');
const assert=(p,m)=>{if(!p)throw Error(m)};
const max=(x,y)=>x>y?x:y;
class ContactIndex extends Frontier {
 constructor(){super();this.blocks=[];}
 addBlock(lo,hi,rec){
  lo=max(lo,this.depth+1n);
  if(lo>hi)return;
  assert(!this.blocks.length||this.blocks.at(-1).hi<lo,'unordered contact blocks');
  this.blocks.push({lo,hi,...rec});
 }
 zeroBlock(H,p,m,h,t){
  assert(h>=1n&&m>=2n*h+1n,'invalid zero block');
  this.addBlock(H+1n,H+2n*h,{kind:'zero',H,p,m,t});
 }
 finalPair(H,p,m,t){
  this.addBlock(H+1n,H+2n,{kind:'pair',H,p,m,t});
 }
 contact(d){
  let b=this.lookup(d);
  if(typeof b==='bigint')return {q:'B',t:b};
  if(b===undefined)return undefined;
  let lo=0,hi=this.blocks.length;
  while(lo<hi){let mid=(lo+hi)>>1;if(this.blocks[mid].hi<d)lo=mid+1;else hi=mid}
  let x=this.blocks[lo];
  if(!x||d<x.lo)return null;
  let n=d-x.H-1n,isD=n%2n===1n,i=n/2n;
  if(x.kind==='pair')return {q:isD?'D':'C',p:x.p+(isD?1n:0n),m:x.m,t:x.t+(isD?1n:0n)};
  let p=x.p+2n*i,m=x.m-2n*i-2n;
  return {q:isD?'D':'C',p:p+(isD?2n:1n),m,
    t:x.t+6n*i*i+(6n*x.p+4n)*i+6n*p+9n+(isD?1n:0n)};
 }
}
// A pure buffered S: D(0^b 1(01)^K,0,U(1,8)), b>=1.
function buffer(g,l,a,r){
 if(a||l.b||!l.n.length)return null;
 let sh=parse(g,r);
 if(!sh||sh[0]!==0n||sh[1]!==1n||sh[2]!==8n)return null;
 let b=l.run(0),tail=l.clone().drop(g,b);
 if(!tail.b||tail.d!==1||tail.n.length!==1||tail.n[0]%2n!==1n)return null;
 return {d:b+1n,K:(tail.n[0]-1n)/2n};
}
function jump(g,l,a,r,t,F){
 let bk=buffer(g,l,a,r);if(!bk)return null;
 let {d,K}=bk,c=F.contact(d);
 if(!c)return null;
 assert(c.t<=t,'future contact used');
 let H=-l.stats().d,tail=H+d+2n*K;
 assert(tail<=F.depth,'unvisited written suffix');
 if(c.q==='B')return {l,a:null,r,dt:c.t+1n,kind:'B'};
 if(c.q==='D'){
  let dt=c.t+4n*K+4n;
  F.finalPair(tail,c.p+K,c.m,t+c.t+4n*K+3n);
  l.drop(g,d+2n*K+2n);
  assert(!l.n.length,'D transfer left not blank');
  F.advance(l.stats().need,[]);
  return {l,a:0,r:u(g,c.p+K+1n,c.m),dt,kind:'D'};
 }
 if(c.q==='C'&&K>=2n){
  l.drop(g,d+3n);
  assert(F.depth===l.stats().need,'C transfer crossed prior frontier');
  return {l,a:0,r:u(g,c.p+2n,c.m),dt:c.t+9n,kind:'C'};
 }
 return null;
}
function prefixIndex(maxSteps=20000,opt={}){
 let g=new Guard(),l=track(new Word()),a=0,r=u(g,1n,8n),t=0n,cache=[],F=new ContactIndex(),
  hits=0,counts={C:0,D:0,B:0},i=0,started=Date.now(),events=0;
 for(;i<maxSteps;i++){
  if(a===null)return {halt:t+18n,i,t,F,cache,hits,counts,events};
  if(opt.stopClock!=null&&t>=opt.stopClock)break;
  let sh=goodShape(g,l,a,r),s=l.stats();
  if(sh&&t>0n){let c={sh,t,...s};if(!cache.length||cache.at(-1).t!==t)cache.push(c)}
  if(opt.observe)opt.observe({i,t,l:l.clone(),a,r:r.clone(),s,F});
  let j=opt.noJump?null:jump(g,l,a,r,t,F);
  if(j){counts[j.kind]++;a=j.a;r=j.r;t+=j.dt;continue}
  let H=-s.d, oldL=l.clone(),oldR=r.clone(),oldA=a,o=tryReuse(g,l,a,r,cache);
  if(o){
   assert(F.depth===l.stats().need,'reuse expanded frontier');hits++;
  }else{
   o=fast(g,l,a,r);
   if(o[1]!==null){
    let end=l.stats().need;
    if(o[4]==='zero-consume'){
     let [,p,m]=parse(g,oldR),h=(-l.stats().d-H)/2n;
     F.zeroBlock(H,p,m,h,t);
    }
    let pts=candidates(g,oldL,oldA,oldR,o[4]).map(([d,c])=>[H+d,t+c]);
    F.advance(end,pts);
   }
  }
  assert(o[0]===l,'left object replaced');
  [,a,r]=o;t+=o[3];events++;
  if(a!==null)assert(F.depth===l.stats().need,'frontier mismatch');
  if(opt.ms&&i%100===0&&Date.now()-started>opt.ms){i++;break}
 }
 return {i,t,F,cache,hits,counts,events,state:{l,a,r,stats:l.stats()}};
}
// Classify a gate at known first contact, independently of actual reachability.
// Returns an exact Good root or an exact intermediate counter, or null.
// For z>=5, E(z,k) enters buffered S in 4 steps.
function classifyGate(F,z,k){
 if(z<5n||k<1n)return null;
 let c=F.contact(z-3n);if(!c)return null;
 if(c.q==='B')return {halt:c.t+5n};
 if(c.q==='D')return {shape:[0n,c.p+k,c.m],t:4n+c.t+4n*k};
 if(k>=3n)return {counter:[k-3n,c.p+2n,c.m],t:4n+c.t+9n};
 return null;
}
function primitiveCheck(ref,clock=2500000n){
 let out=prefixIndex(1000000,{stopClock:clock}),q=[3,0,0n,ref.U(1n,8n)],x=0n,depth=0n,
  known={B:0,C:0,D:0},g=new Guard();
 assert(out.t>=clock&&!out.halt,'accelerator insufficient prefix');
 for(let t=0n;t<clock;t++){
  let next=ref.move(q);assert(next,'reference halted');
  x+=q[0]===3||q[0]===4&&q[1]||q[0]===5&&!q[1]?1n:-1n;
  q=next;
  if(-x>depth){
   depth=-x;let c=out.F.contact(depth);
   if(!c)continue;
   let want={B:1,C:2,D:3}[c.q];
   assert(q[0]===want&&q[1]===0&&q[2]===0n&&c.t===t+1n,'contact mismatch '+depth);
   if(c.q!=='B')assert(q[3]===u(g,c.p,c.m,c.q==='C'?1n:0n).int(),'contact right mismatch '+depth);
   known[c.q]++;
  }
 }
 // Check the whole final indexed state against primitive if reasonably small.
 return {clock,depth,known,counts:out.counts,blocks:out.F.blocks.length,points:out.F.points.length};
}
function checkGates(ref,F,limit=250n){
 let g=new Guard(),tested={B:0,C:0,D:0};
 for(let z=6n;z<=limit;z+=4n)for(let k=6n;k<=18n;k+=6n){
  let c=F.contact(z-3n),ans=classifyGate(F,z,k);if(!ans)continue;
  let l=new Word().prepend(g,0,1,2n*k).prepend(g,0,0,z),r=u(g,0n,6n),a=0;
  // E representation includes the scanned cell in l.
  let q=[4,l.b,l.clone().drop(g,1n).int(),r.int()];
  let duration=ans.halt??ans.t;
  if(duration>1000000n)continue;
  for(let t=0n;t<duration;t++){q=ref.move(q);if(!q){assert(ans.halt===t+1n,'unexpected halt');break}}
  if(ans.halt)assert(!q,'missed halt');
  else if(ans.shape){let [,p,m]=ans.shape;assert(q&&q[0]===3&&q[1]===0&&q[2]===0n&&q[3]===ref.U(p,m),'D gate mismatch');}
  else {let [j,p,m]=ans.counter;assert(q&&q[0]===3&&q[1]===0&&q[2]===ref.U(j,1n)&&q[3]===ref.U(p,m),'C gate mismatch');}
  tested[c.q]++;
 }
 return tested;
}
function summary(out){return {i:out.i,t:out.t,depth:out.F.depth,blocks:out.F.blocks.length,
 points:out.F.points.length,hits:out.hits,counts:out.counts,events:out.events,halt:out.halt,state:out.state}}
module.exports={ContactIndex,buffer,jump,prefixIndex,classifyGate,primitiveCheck,checkGates,summary};
if(require.main===module){
 let mode=process.argv[2]||'summary',ref=require('./counter_return.js');
 let o=mode==='check'?primitiveCheck(ref,BigInt(process.argv[3]||2500000)):
  mode==='gates'?checkGates(ref,prefixIndex(3000).F):summary(prefixIndex(Number(process.argv[3]||20000),{noJump:mode==='baseline'}));
 console.log(JSON.stringify(o,(_,v)=>typeof v==='bigint'?v.toString():v,2));
}
