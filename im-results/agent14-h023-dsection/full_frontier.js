// H023 complete compressed first-contact atlas for the finite authentic prefix.
// Long zero blocks are indexed by formulas; all other fresh cells are recovered
// from the terminal e000/D11 or root-zero primitive paths, never expanded tape.
"use strict";
const {Guard,Word,goodShape}=require('./rle_return.js');
const {u,fast,parse}=require('./arithmetic_return.js');
const {track,tryReuse}=require('./prefix_return.js');
const {ContactIndex,jump}=require('./contact_index.js');
const {candidates}=require('./frontier_b.js');
const {GrammarIndex,Grammar,admissible,W,summary}=require('./admissible_frontier.js');
const assert=(p,m)=>{if(!p)throw Error(m)};
const mod4=x=>(x%4n+4n)%4n;
const odd=x=>x%2n===1n;
function fromBlock(g,c){return c.q==='B'?{q:'B',t:c.t}: {q:c.q,t:c.t,r:u(g,c.p,c.m,c.q==='C'?1n:0n)}}
class Atlas extends ContactIndex{
 constructor(){super();this.single=new Map()}
 put(d,t,q,r,old,end){
  if(d<=old||d>end)return;
  assert(!this.single.has(d),'duplicate singleton '+d);
  this.single.set(d,{q,t,r:r.clone()});
 }
 raw(g,d){return this.single.get(d)??(super.contact(d)?fromBlock(g,super.contact(d)):null)}
 e000(g,H,t,R,old,end){
  // H,t are the final D depth and time. The right ray before the
  // four consecutive left moves is the final ray with 4 cells removed.
  let e=R.clone().drop(g,4n);
  this.put(H-4n,t-4n,'E',e,old,end);
  this.put(H-3n,t-3n,'A',e.clone().prepend(g,1,0,1n),old,end);
  this.put(H-2n,t-2n,'B',e.clone().prepend(g,1,0,2n),old,end);
  this.put(H-1n,t-1n,'C',e.clone().bits(g,[0,1,1]),old,end);
  this.put(H,t,'D',R,old,end);
 }
 d11(g,H,t,R,old,end){
  this.put(H-1n,t-1n,'C',R.clone().drop(g,1n),old,end);
  this.put(H,t,'D',R,old,end);
 }
 zeroIntro(g,H,t,p,m,old,end){
  let base=u(g,p,m).prepend(g,0,0,1n);
  let four=base.clone().prepend(g,1,0,4n).prepend(g,1,1,2n);
  this.e000(g,H+5n,t+7n,four,old,end);
  let two=base.clone().prepend(g,1,0,2n).prepend(g,1,1,6n);
  this.d11(g,H+7n,t+23n,two,old,end);
 }
 covered(){
  let n=BigInt(this.single.size);
  for(let b of this.blocks)n+=b.hi-b.lo+1n;
  assert(n===this.depth,'incomplete atlas '+n+' != '+this.depth);
  return n;
 }
}
function fullPrefix(max=2300,opt={}){
 let g=new Guard(),l=track(new Word()),a=0,r=u(g,1n,8n),t=0n,cache=[],F=new Atlas(),hits=0,counts={},i=0;
 for(;i<max;i++){
  if(a===null)return {halt:t+18n,i,t,F,counts,hits};
  if(opt.stopClock!=null&&t>=opt.stopClock)break;
  let sh=goodShape(g,l,a,r),s=l.stats();
  if(sh&&t>0n&&(!cache.length||cache.at(-1).t!==t))cache.push({sh,t,...s});
  if(opt.observe&&opt.observe({i,t,l,a,r,s,F})===false)break;
  let old=F.depth,H=-s.d,oldL=l.clone(),oldA=a,oldR=r.clone(),j=jump(g,l,a,r,t,F);
  if(j){a=j.a;r=j.r;t+=j.dt;counts['jump'+j.kind]=(counts['jump'+j.kind]||0)+1;continue}
  let o=tryReuse(g,l,a,r,cache);
  if(o){assert(F.depth===l.stats().need,'reuse expanded frontier');hits++}
  else{
   o=fast(g,l,a,r);let [,aa,R,dt,kind]=o,end=l.stats().need,finalH=-l.stats().d;
   counts[kind]=(counts[kind]||0)+1;
   if(aa!==null){
    if(end>old){
     if(kind==='zero-consume'){
      let [,p,m]=parse(g,oldR),h=(finalH-H)/2n;F.zeroBlock(H,p,m,h,t);
     }else if(kind.startsWith('zero-')){
      let [,p,m]=parse(g,oldR);F.zeroIntro(g,H,t,p,m,old,end);
      if(end>H+7n){assert(kind==='zero-even-transfer'&&m===1n&&finalH===end,'unexplained zero exit');F.e000(g,finalH,t+dt,R,old>end?old:(old>H+7n?old:H+7n),end);}
     }else if(kind==='single'||kind==='base'&&!oldA&&!oldR.b){
      assert(finalH===end,'E exit not final frontier');F.e000(g,finalH,t+dt,R,old,end);
     }else if(kind==='odd-counter'||kind==='counter-edge'||kind==='base'&&oldA&&oldR.b){
      assert(finalH===end,'D11 exit not final frontier');F.d11(g,finalH,t+dt,R,old,end);
     }else throw Error('unexplained fresh depth '+kind);
    }
    let pts=candidates(g,oldL,oldA,oldR,kind).map(([d,c])=>[H+d,t+c]);
    F.advance(end,pts);
   }
  }
  assert(o[0]===l,'left object replaced');
  [,a,r]=o;t+=o[3];
  if(a!==null)assert(F.depth===l.stats().need,'frontier mismatch');
 }
 F.covered();
 return {i,t,F,counts,hits,state:{l,a,r,s:l.stats()}};
}
function classify(g,c,d){
 if(!c||!c.r)return c?.q==='B'?{q:'B',t:c.t}:null;
 let {q,t,r}=c,sh=parse(g,r);
 if(q==='B')return {q:'B',t};
 if(q==='C'&&sh&&sh[0]===1n&&odd(sh[2])&&odd(sh[1]+(sh[2]-1n)/2n))
  return {q:'C',p:sh[1],m:sh[2],t};
 if(q==='D'&&sh&&sh[0]===0n&&odd(sh[1])&&sh[2]%4n===0n)
  return {q:'D',p:sh[1],m:sh[2],t};
 if(q==='E'){
  if(sh&&sh[0]===0n&&sh[1]===0n&&sh[2]>=4n&&sh[2]%2n===0n){
   let p=(sh[2]-4n)/2n;if(odd(p))return {q:'Eexpand',p,t};
  }
  if(r.run(1)===2n){
   let x=r.clone().drop(g,2n);
   if(x.run(0)===1n){let s=parse(g,x.drop(g,1n));if(s&&s[0]===0n&&odd(s[2])&&odd(s[1]+(s[2]-1n)/2n))
    return {q:'Ezero',p:s[1],m:s[2],t}}
  }
 }
 if(q==='D'){
  let P=r.pair(g,1),x=r.clone().drop(g,2n*P);
  if(odd(P)&&x.run(1)===4n){
   x.drop(g,4n);
   if(x.run(0)===1n){let s=parse(g,x.drop(g,1n));if(s&&s[0]===0n&&odd(s[2])&&odd(s[1]+(s[2]-1n)/2n))
    return {q:'T',P,p:s[1],m:s[2],t}}
  }
 }
 return null;
}
function seed(start=2200,max=2300){
 let g=new Guard(),model=null;
 let o=fullPrefix(max,{observe:({i,t,l,a,r,s,F})=>{
  if(i<start||a||l.b!==1||l.d!==1||l.n.length!==1||!odd(l.n[0]))return;
  let sh=parse(g,r);if(!sh||String(sh)!=='0,1,5')return;
  let J=(l.n[0]-1n)/2n,c={tag:'counter',j:J,p:1n,m:5n};
  if(F.depth!==-s.d+2n*J+1n||!admissible(c,F.depth))return;
  let G=new GrammarIndex(F);let bad=[],counts={},eligibleSingle=0n;
  for(let [d,c] of F.single){
   if(mod4(d)!==3n)continue;
   eligibleSingle++;
   let a=classify(g,c,d);if(a){G.special.set(d,a);counts[a.q]=(counts[a.q]||0)+1}
   else bad.push({d,...c});
  }
  let badBlocks=[],badCount=BigInt(bad.length),eligible=0n;
  for(let b of F.blocks){
   let d=b.lo+(3n-mod4(b.lo)+4n)%4n;
   if(d>b.hi)continue;
   let n=(b.hi-d)/4n+1n;eligible+=n;
   if(!classify(g,F.raw(g,d),d)){let hi=d+4n*(n-1n);badBlocks.push({lo:d,hi,n,b});badCount+=n}
  }
  let last=0n;for(let x of bad)if(x.d>last)last=x.d;for(let x of badBlocks)if(x.hi>last)last=x.hi;
  model=new Grammar(c,G,t);model.seed={i,t,F:F.depth,J,W:W(c,F.depth)};
  model.atlas={singles:F.single.size,blocks:F.blocks.length,eligible:eligible+eligibleSingle,eligibleBlock:eligible,eligibleSingle,badCount,badBlocks:badBlocks.length,badSingles:bad.length,lastDefect:last,classes:counts};
  model.defects={bad,badBlocks};return false;
 }});
 assert(model,'no seed');
 return {model,o};
}
function primitiveCheck(ref,clock=2500000n){
 let g=new Guard(),o=fullPrefix(1000000,{stopClock:clock}),q=[3,0,0n,ref.U(1n,8n)],x=0n,d=0n,n=0;
 assert(o.t>=clock&&!o.halt,'insufficient prefix');
 for(let t=0n;t<clock;t++){
  let next=ref.move(q);assert(next,'reference halted');
  x+=q[0]===3||q[0]===4&&q[1]||q[0]===5&&!q[1]?1n:-1n;q=next;
  if(-x>d){d=-x;let c=o.F.raw(g,d);assert(c,'missing contact '+d);
   assert(c.t===t+1n&&'ABCDEF'[q[0]]===c.q&&q[1]===0&&q[2]===0n,'wrong contact '+d);
   if(c.r)assert(c.r.int()===q[3],'right ray '+d);n++;}
 }
 return {clock,d,n,singles:o.F.single.size,blocks:o.F.blocks.length};
}
module.exports={Atlas,fullPrefix,classify,seed,primitiveCheck};
if(require.main===module){
 let mode=process.argv[2]||'seed',o=mode==='check'?primitiveCheck(require('./counter_return.js'),BigInt(process.argv[3]||2500000)):
  seed().model;
 if(mode==='seed')o={seed:o.seed,atlas:o.atlas};
 if(mode==='run'){let m=o;m.run(Number(process.argv[3]||100000),{ms:Number(process.argv[4]||12000)});o={...summary(m),atlas:m.atlas};}
 console.log(JSON.stringify(o,(_,v)=>typeof v==='bigint'?v.toString():v,2));
}
