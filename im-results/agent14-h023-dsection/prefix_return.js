// Self-prefix reuse with exact arbitrary-tail certificates for H023.
// Run from blank-left D0 U(1,8), which is the genuine step-18 configuration.
"use strict";
const {Guard,Word,goodShape}=require('./rle_return.js');
const {u,fast,parse,es}=require('./arithmetic_return.js');
function track(l,d=0n,need=0n){
 let dp=l.drop.bind(l),pp=l.prepend.bind(l);
 l.drop=function(g,k){d-=k;if(-d>need)need=-d;return dp(g,k)};
 l.prepend=function(g,b,e,k){d+=k;return pp(g,b,e,k)};
 l.stats=()=>({d,need});
 l.shift=function(g,delta,req){if(req-d>need)need=req-d;if(delta<0n)l.drop(g,-delta);else l.prepend(g,0,0,delta);return l};
 return l;
}
function pick(cache,z){let lo=0,hi=cache.length;while(lo<hi){let mid=Math.floor((lo+hi)/2);if(cache[mid].need<=z)lo=mid+1;else hi=mid}return lo?cache[lo-1]:null}
function tryReuse(g,l,a,r,cache){
 if(a||!l.n.length||l.b||r.b!==1||r.n.length>3)return null;
 let z=l.run(0),rp=parse(g,r);
 if(!rp||rp[0]!==0n||rp[1]!==1n||rp[2]!==8n)return null;
 let c=pick(cache,z);if(!c)return null;
 if(l.shift)l.shift(g,c.d,c.need);else if(c.d<0n)l.drop(g,-c.d);else l.prepend(g,0,0,c.d);
 return [l,0,u(g,c.sh[1],c.sh[2],c.sh[0]),c.t];
}
function prefix(max=20000,ms=0,previous=null,observe=null){
 let g=new Guard(),l=previous?track(new Word(previous.state.l.b,previous.state.l.d,previous.state.l.n.slice()),previous.state.disp,previous.state.need):track(new Word()),
 a=previous?previous.state.a:0,r=previous?new Word(previous.state.r.b,previous.state.r.d,previous.state.r.n.slice()):u(g,1n,8n),t=previous?previous.t:0n,
 cache=previous?previous.cache.slice():[],hits=previous?previous.hits:0,startIndex=previous?previous.i:0;
 let started=Date.now(),i=startIndex;
 for(;i<max;i++){
  if(a===null)return {halt:t+18n,i,t,cache,hits};
  let sh=goodShape(g,l,a,r);
  if(sh&&t>0n){let s=l.stats(),last=cache[cache.length-1];if(last&&s.need<last.need)throw Error('nonmonotone envelope');
   if(!last||last.t!==t){let c={sh,t,...s};cache.push(c);if(observe)observe(c,i)}}
  let o=tryReuse(g,l,a,r,cache);
  if(o)hits++;else o=fast(g,l,a,r);
  let [x,b,y,c]=o;if(x!==l)throw Error('left object replaced');l=x;a=b;r=y;t+=c;
  if(ms&&i%100===0&&Date.now()-started>ms){i++;break}
 }
 return {i,t,cache,hits,state:{l:{b:l.b,d:l.d,n:l.n},a,r:{b:r.b,d:r.d,n:r.n},disp:l.stats().d,need:l.stats().need}};
}
function gateCached(z,k,cache,max=1000000){
 let g=new Guard(),l=new Word().prepend(g,0,1,2n*k).prepend(g,0,0,z),r=u(g,0n,6n),a,t;
 [l,a,r,t]=es(g,l,r);let hits=0;
 for(let i=0;i<max;i++){
  if(a===null)return {halt:t,i,hits};
  let sh=goodShape(g,l,a,r);if(sh)return {shape:sh,t,i,hits};
  let o=tryReuse(g,l,a,r,cache);if(o)hits++;else o=fast(g,l,a,r);let c;[l,a,r,c]=o;t+=c;
 }
 return {timeout:max,t,hits}
}
function check(ref,ar){
 let first=prefix(800),g=new Guard(),n=0;
 // Transplant actual blank prefix to every small nonzero tail; compare primitive
 // transitions for bounded clock, not the accelerator's chosen macro endpoints.
 for(let c of first.cache){if(c.t>40000n)break;
  for(let tail=1n;tail<16n;tail++){
   let z=c.need+(tail%4n),l=Word.fromInt(tail).prepend(g,0,0,z),r=u(g,1n,8n),q=[3,0,l.int(),r.int()];
   for(let j=0n;j<c.t;j++){q=ref.move(q);if(!q)throw Error('transplanted halt')}
   let want=Word.fromInt(tail).prepend(g,0,0,z+c.d),right=u(g,c.sh[1],c.sh[2],c.sh[0]);
   if(q[0]!==3||q[1]!==0||q[2]!==want.int()||q[3]!==right.int())throw Error('transplant mismatch');n++;
  }
 }
 let tests=[[714n,1116n],[22454n,25368n],[2570397390n,27525463524n],[119289355497398n,26957098848552n]];
 let gateRows=tests.map(([z,k])=>{let a=ar.gate(z,k,1000000),b=gateCached(z,k,first.cache);
  if(a.halt!==b.halt||a.t!==b.t||String(a.shape)!==String(b.shape))throw Error('gate mismatch');return {z,k,old:a.i,new:b.i,shape:b.shape,t:b.t,halt:b.halt}});
 return {transplants:n,gateRows}
}
module.exports={prefix,gateCached,track,pick,tryReuse,check};
if(require.main===module){
 let mode=process.argv[2]||'prefix';
 let o=mode==='check'?check(require('./counter_return.js'),require('./arithmetic_return.js')):prefix(Number(process.argv[3]||20000));
 if(mode!=='check'){let last=o.cache.at(-1);o={...o,cache:o.cache.length,last}}
 console.log(JSON.stringify(o,(_,v)=>typeof v==='bigint'?v.toString():v,2));
}
