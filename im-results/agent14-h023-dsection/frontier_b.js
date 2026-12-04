// H023 exact first-contact B frontier, using the existing arbitrary-tail macros.
// Only a finite computed prefix is classified. No blank-origin decision is presumed.
"use strict";
const {Guard,Word,goodShape}=require('./rle_return.js');
const {u,fast,parse}=require('./arithmetic_return.js');
const {track,tryReuse}=require('./prefix_return.js');
const assert=(p,m)=>{if(!p)throw Error(m)};
function eCandidate(g,l,offset,time){
 let k=l.pair(g,0),tail=l.clone().drop(g,2n*k);
 // E(01)^k consumes 2k cells; E000 reaches B two moves after E entry.
 return !tail.b&&!tail.peek(g,2)?[[offset+2n*k+3n,time+2n*k+2n]]:[];
}
function candidates(g,l,a,r,kind){
 if(kind==='base')return !a&&!r.b?eCandidate(g,l,0n,3n):[];
 if(kind==='single'){let [,p]=parse(g,r);return eCandidate(g,l,0n,4n*p+7n)}
 if(kind.startsWith('zero-')&&kind!=='zero-consume'){
  // root_zero: D -> E -> A -> E -> A -> B; displacement -3.
  let out=[[3n,5n]], [,p,m]=parse(g,r);
  // Only m=1 can consume the whole newly inserted (01)^k prefix.
  if(kind==='zero-even-transfer'&&m===1n){
   let tail=l.clone().drop(g,7n);
   out.push(...eCandidate(g,tail,7n,31n+7n*p+3n*m+18n+2n*(p+4n)));
  }
  return out;
 }
 return [];
}
class Frontier {
 constructor(){this.depth=0n;this.points=[]}
 advance(end,points){
  assert(end>=this.depth,'nonmonotone frontier');
  let ps=points.filter(([d])=>d>this.depth&&d<=end);
  for(let p of ps){
   assert(!this.points.length||this.points.at(-1)[0]<p[0],'nonordered B records');
   this.points.push(p);
  }
  this.depth=end;
 }
 // undefined = not yet visited; null = visited, first state not B; BigInt = B arrival time.
 lookup(d){
  if(d<1n||d>this.depth)return undefined;
  let lo=0,hi=this.points.length;
  while(lo<hi){let mid=(lo+hi)>>1;if(this.points[mid][0]<d)lo=mid+1;else hi=mid}
  return this.points[lo]?.[0]===d?this.points[lo][1]:null;
 }
}
function prefixB(max=20000,stopClock=null){
 let g=new Guard(),l=track(new Word()),a=0,r=u(g,1n,8n),t=0n,
 cache=[],F=new Frontier(),hits=0,i=0;
 for(;i<max;i++){
  if(a===null)return {halt:t+18n,i,t,F,cache,hits};
  if(stopClock!==null&&t>=stopClock)break;
  let sh=goodShape(g,l,a,r),s=l.stats();
  if(sh&&t>0n){let c={sh,t,...s};if(!cache.length||cache.at(-1).t!==t)cache.push(c)}
  let H=-s.d, oldL=l.clone(),oldR=r.clone(),oldA=a,o=tryReuse(g,l,a,r,cache);
  if(o){
   // The reuse buffer precedes a nonzero cell, hence lies wholly in the
   // already-visited interval. It cannot create any new frontier labels.
   assert(F.depth===l.stats().need,'reuse expanded frontier');hits++;
  }else{
   o=fast(g,l,a,r);
   if(o[1]!==null){
    let pts=candidates(g,oldL,oldA,oldR,o[4]).map(([d,c])=>[H+d,t+c]);
    F.advance(l.stats().need,pts);
   }
  }
  assert(o[0]===l,'left object replaced');
  [,a,r]=o;t+=o[3];
  if(a!==null)assert(F.depth===l.stats().need,'frontier mismatch');
 }
 return {i,t,F,cache,hits,state:{l,a,r,stats:l.stats()}};
}
function primitiveCheck(ref,clock=11000000n){
 let out=prefixB(1000000,clock),q=[3,0,0n,ref.U(1n,8n)],x=0n,depth=0n,bs=0;
 assert(out.t>=clock&&!out.halt,'accelerator insufficient prefix');
 for(let t=0n;t<clock;t++){
  let next=ref.move(q);assert(next,'reference halted');
  x+=q[0]===3||q[0]===4&&q[1]||q[0]===5&&!q[1]?1n:-1n;
  q=next;
  if(-x>depth){
   depth=-x;let want=q[0]===1?t+1n:null,got=out.F.lookup(depth);
   assert(want===got,'B record '+depth+' expected '+want+' got '+got);
   if(want!==null)bs++;
  }
 }
 assert(bs===out.F.points.filter(([,t])=>t<=clock).length,'extra B records');
 return {clock,depth,bs,records:out.F.points.filter(([,t])=>t<=clock)};
}
function families(F){
 // Direct C gates require z = d+3 = 2 mod 4, z>=6.
 return F.points.filter(([d])=>d>=3n&&d%4n===3n).map(([d,t])=>({z:d+3n,arrival:t,gateQuery:t+5n}));
}
function counterFamily(s,z,arrival){
 let r=3n**(s+1n)-1n,h=r-1n-z/2n;
 assert(z>=6n&&z%4n===2n&&h>=0n&&h<r,'invalid direct C family level');
 let J=3n**(s+2n)-s-z-7n;
 let T=81n*(9n**s-1n)/8n+27n*(3n**s-1n)/2n-2n*s+9n*h*h+54n*h+87n+3n*z+arrival;
 return {s,z,h,J,query:T};
}
function summary(out){
 let F=out.F,fs=families(F),s=0n;
 while(2n*(3n**(s+1n)-1n)-5n<=F.depth)s++;
 let top=s-1n,limit=2n*(3n**(top+1n)-1n)-5n;
 return {i:out.i,clock:out.t,depth:F.depth,records:F.points.length,
   families:fs.length,completeLevel:top,
   contactHaltersAtCompleteLevel:fs.filter(f=>f.z-3n<=limit).length,
   first:fs.slice(0,8),last:fs.at(-1),hits:out.hits,halt:out.halt};
}
function verifyPrepared(ref,J,expected){
 let c=ref.C(J);
 for(let t=1n;t<=expected;t++){
  let d=ref.move(c);
  if(!d){assert(t===expected&&c[0]===1&&c[1]===1,'unexpected halt');return {J,query:t}}
  c=d;
 }
 throw Error('did not halt');
}
module.exports={prefixB,Frontier,candidates,primitiveCheck,families,counterFamily,summary,verifyPrepared};
if(require.main===module){
 let mode=process.argv[2]||'summary',ref=require('./counter_return.js');
 let out=mode==='check'?primitiveCheck(ref,BigInt(process.argv[3]||11000000)):
   mode==='prepared'?verifyPrepared(ref,3158n,17808348n):
   summary(prefixB(Number(process.argv[3]||20000)));
 console.log(JSON.stringify(out,(_,v)=>typeof v==='bigint'?v.toString():v,2));
}
