// H023 admissible frontier recurrence. No tape word is materialized after
// the authenticated numerical prefix. Exceptional exits are explicit;
// a finite run is not an all-time safety theorem.
"use strict";
const {Guard,Word}=require('./rle_return.js');
const {parse,oddDrain}=require('./arithmetic_return.js');
const {ContactIndex,prefixIndex}=require('./contact_index.js');
const assert=(p,m)=>{if(!p)throw Error(m)};
const mod4=x=>(x%4n+4n)%4n;
const odd=x=>x%2n===1n;
const cls=(p,m)=>m>0n&&odd(m)&&odd(p+(m-1n)/2n);
class GrammarIndex extends ContactIndex{
 constructor(old){super();this.special=new Map();
  if(old){this.depth=old.depth;this.blocks=old.blocks.map(x=>({...x}));this.points=old.points.map(x=>x.slice());}}
 birth(d,c){assert(d>this.depth,'not a fresh contact');if(mod4(d)===3n)this.special.set(d,c)}
 contact(d){return this.special.get(d)??super.contact(d)}
}
function W(s,F){
 switch(s.tag){
 case 'counter':return 2n*s.j+1n+2n*s.p+s.m-F;
 case 'U':return 2n*s.p+s.m-F;
 case 'Z':return 2n+2n*s.q+s.m-F;
 case 'T':return 2n*s.P+5n+2n*s.q+s.m-F;
 case 'I':return 2n*s.P+3n+2n*s.q+s.m-F;
 default:throw Error('unknown state');
 }
}
function admissible(s,F){
 let w=mod4(W(s,F)),f=mod4(F);
 if(s.tag==='counter')return cls(s.p,s.m)&&w===3n-2n*(s.j%2n)&&f===1n;
 if(s.tag==='U')return s.m>0n&&(odd(s.m)?w===1n:odd(s.p)&&w===3n);
 if(s.tag==='Z')return cls(s.q,s.m)&&w===3n&&f===2n;
 if(s.tag==='T'||s.tag==='I')return odd(s.P)&&cls(s.q,s.m)&&w===3n&&f===(s.tag==='T'?3n:1n);
 return false;
}
class Grammar{
 constructor(s,F,t){this.s=s;this.F=F;this.t=t;this.n=0;this.gates={};this.events={};this.stop=null;}
 go(s,t){this.s=s;this.t+=t;this.n++;
  assert(admissible(s,this.F.depth),'class exit '+JSON.stringify(s,(_,v)=>typeof v==='bigint'?String(v):v));
 }
 event(k){this.events[k]=(this.events[k]||0)+1}
 gate(k){this.gates[k]=(this.gates[k]||0)+1}
 step(){
  if(this.stop)return;
  let s=this.s,F=this.F,H=F.depth,t=this.t;assert(admissible(s,H),'bad input class');
  this.event(s.tag);
  if(s.tag==='counter'){
   let [z,p,m,dt]=oddDrain(s.j,s.p,s.m);
   F.advance(H+1n,[]);this.go(z?{tag:'Z',q:p,m}:{tag:'U',p,m},dt);return;
  }
  if(s.tag==='U'){
   let {p,m}=s,h=(m-1n)/2n,dt=6n*h*h+(6n*p+4n)*h;
   if(h){F.zeroBlock(H,p,m,h,t);F.advance(H+2n*h,[]);H=F.depth;p+=2n*h;m-=2n*h;t+=dt;}
   if(m===2n){this.go({tag:'counter',j:p-1n,p:1n,m:5n},dt+2n*p+25n);return;}
   assert(m===1n,'invalid plain remainder');
   let cost=4n*p+11n;
   F.birth(H+1n,{q:'Eexpand',p,t:t+cost-4n});
   F.birth(H+5n,{q:'D',p:1n,m:2n*p+6n,t:t+cost});
   F.advance(H+5n,[[H+3n,t+cost-2n]]);
   this.go({tag:'U',p:1n,m:2n*p+6n},dt+cost);return;
  }
  if(s.tag==='Z'){
   let {q,m}=s;
   F.birth(H+1n,{q:'Ezero',p:q,m,t:t+3n});
   F.birth(H+5n,{q:'T',P:1n,p:q,m,t:t+7n});
   F.advance(H+5n,[[H+3n,t+5n]]);
   this.go({tag:'T',P:1n,q,m},7n);return;
  }
  if(s.tag==='T'){
   F.advance(H+2n,[]);
   this.go({tag:'I',P:s.P+2n,q:s.q,m:s.m},6n*s.P+10n);return;
  }
  assert(s.tag==='I','unhandled grammar state');
  let {P,q,m}=s;
  if(odd(q)){
   let k=P+q+2n,entry=2n*P+2n+7n*(q+1n);
   if(m===1n){this.go({tag:'counter',j:k-2n,p:1n,m:5n},entry+23n);return;}
   let dt=entry+4n*k+4n;
   F.birth(H+2n,{q:'D',p:k+1n,m:m-1n,t:t+dt});F.advance(H+2n,[]);
   this.go({tag:'U',p:k+1n,m:m-1n},dt);return;
  }
  // Internal even transfer yields the exception E(z,k).
  let k=P+q+1n,z=m-1n,K=k-1n,entry=2n*P+2n+7n*q+3n*m+18n;
  assert(k>=4n&&!odd(k)&&z%4n===2n,'invalid even gate');
  if(z===2n){
   // SmallGate.lean proves these successful returns; their frontier parity
   // need not remain in the admissible class, so stop rather than extrapolate.
   let ret=k===4n?{p:5n,m:6n,dt:42n}:k===6n?{p:8n,m:4n,dt:90n}:{p:k+2n,m:11n,dt:4n*k+403n};
   this.stop={kind:'small-z2-parity-exit',k,z,clock:t+entry,F:H,return:ret,returnClock:t+entry+ret.dt};return;
  }
  let d=z-3n;
  if(d>H){
   // The S -> buffered S prefix leaves at least H zero cells.
   // Source FrameRenewal applies once its actual SafePath is certified.
   this.stop={kind:'future-frame-candidate',d,k,z,F:H,clock:t+entry+4n,
    inputDepth:H,outputDepth:d+2n*K,displacement:d+2n*K-H};
   return;
  }
  let c=F.contact(d);
  if(!c){this.stop={kind:'legacy-unknown',d,k,z,F:H,clock:t+entry};return;}
  assert(c.t<=t,'future contact used');
  this.gate(c.q);
  if(c.q==='B'){this.stop={kind:'halt',d,k,z,F:H,query:t+entry+4n+c.t+1n+18n};return;}
  let dt=entry+4n+c.t,next;
  if(c.q==='C'&&cls(c.p,c.m)&&mod4(1n+2n*c.p+c.m-d)===1n){
   next={tag:'counter',j:K-2n,p:c.p+2n,m:c.m};dt+=9n;
  }else if(c.q==='D'&&odd(c.p)&&!odd(c.m)&&mod4(2n*c.p+c.m-d)===3n){
   next={tag:'U',p:c.p+k,m:c.m};dt+=4n*k;
   F.birth(H+2n,{q:'D',p:next.p,m:next.m,t:t+dt});F.advance(H+2n,[]);
  }else if(c.q==='Eexpand'&&odd(c.p)&&mod4(2n*c.p+4n-d)===3n){
   next={tag:'counter',j:K-1n,p:1n,m:2n*c.p+3n};dt+=5n;
  }else if(c.q==='Ezero'&&cls(c.p,c.m)&&mod4(3n+2n*c.p+c.m-d)===3n){
   next={tag:'counter',j:K-1n,p:c.p+2n,m:c.m};dt+=5n;
  }else if(c.q==='T'&&odd(c.P)&&cls(c.p,c.m)&&mod4(2n*c.P+5n+2n*c.p+c.m-d)===3n){
   next={tag:'T',P:c.P+k,q:c.p,m:c.m};dt+=4n*k;
   F.birth(H+2n,{q:'T',P:next.P,p:next.q,m:next.m,t:t+dt});F.advance(H+2n,[]);
  }else{
   this.stop={kind:'legacy-nonadmissible',d,k,z,F:H,clock:t+entry,contact:c};return;
  }
  this.go(next,dt);
 }
 run(n,opt={}){
  let start=Date.now();
  for(let i=0;i<n&&!this.stop;i++){
   if(opt.observe)opt.observe(this);
   this.step();
   if(opt.ms&&i%100===0&&Date.now()-start>opt.ms)break;
  }
  return this;
 }
}
function distinguished(g,l,a,r,s,F){
 if(a!==0||l.b!==1||l.d!==1||l.n.length!==1||!odd(l.n[0]))return null;
 let sh=parse(g,r);
 if(!sh||sh[0]!==0n||sh[1]!==1n||sh[2]!==5n)return null;
 let j=(l.n[0]-1n)/2n;
 if(F.depth!==-s.d+2n*j+1n)return null;
 return {tag:'counter',j,p:1n,m:5n};
}
function seeded(start=2200,stop=2300,compare=false){
 let g=new Guard(),model=null,rows=[];
 let out=prefixIndex(stop,{observe:({i,t,l,a,r,s,F})=>{
  if(i<start)return;
  let c=distinguished(g,l,a,r,s,F);if(!c)return;
  if(!model){if(!admissible(c,F.depth))return;model=new Grammar(c,new GrammarIndex(F),t);model.seed={i,t,F:F.depth,J:c.j,W:W(c,F.depth)};}
  if(compare)rows.push({j:c.j,t,F:F.depth,W:W(c,F.depth)});
 }});
 assert(model,'no admissible seed');
 return {model,rows,out};
}
function compare(n=20000){
 let {model,rows}=seeded(2200,n,true),i=0;
 model.run(10*n,{observe:g=>{
  let s=g.s;
  if(s.tag==='counter'&&s.p===1n&&s.m===5n&&i<rows.length){
   let x=rows[i++];
   assert(x.j===s.j&&x.t===g.t&&x.F===g.F.depth&&x.W===W(s,g.F.depth),'distinguished mismatch '+i);
  }
  if(i===rows.length){g.stop={kind:'comparison-complete'};}
 }});
 assert(i===rows.length,'insufficient comparison '+i+'/'+rows.length);
 return {compared:i,steps:model.n,gates:model.gates,seed:model.seed};
}
function summary(g){return {seed:g.seed,n:g.n,t:g.t,depth:g.F.depth,W:W(g.s,g.F.depth),s:g.s,
 blocks:g.F.blocks.length,special:g.F.special.size,B:g.F.points.length,gates:g.gates,events:g.events,stop:g.stop}}
module.exports={Grammar,GrammarIndex,W,admissible,seeded,compare,summary};
if(require.main===module){
 let mode=process.argv[2]||'run',n=Number(process.argv[3]||20000);
 let o=mode==='check'?compare(n):summary(seeded().model.run(n,{ms:Number(process.argv[4]||0)}));
 console.log(JSON.stringify(o,(_,v)=>typeof v==='bigint'?v.toString():v,2));
}
