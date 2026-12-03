// H023 edge-run tape and guarded affine translation accelerator. Standard Node.js.
"use strict";
function base(v){return Array.isArray(v)?v[0]:v}

function slope(v){return Array.isArray(v)?v[1]:0n}

function lin(b,s){return s===0n?b:[b,s]}

function add(a,b){return lin(base(a)+base(b),slope(a)+slope(b))}

function sub(a,b){return lin(base(a)-base(b),slope(a)-slope(b))}

function mul(a,k){return lin(base(a)*k,slope(a)*k)}

class Guard {
 constructor(){this.max=null}
 limit(n){if(n<0n)throw Error("negative guard bound");if(this.max===null||n<this.max)this.max=n}
 ge(a,b){let d=base(a)-base(b),s=slope(a)-slope(b);if(d>=0n){if(s<0n)this.limit(d/(-s));return true}if(s>0n)this.limit((-d-1n)/s);return false}
 eq(a,b){let d=base(a)-base(b),s=slope(a)-slope(b);if(d===0n){if(s)this.limit(0n);return true}if(d>0n&&s<0n)this.limit((d-1n)/(-s));if(d<0n&&s>0n)this.limit((-d-1n)/s);return false}
 pos(a){return this.ge(a,1n)}
 parity(a){if(slope(a)&1n)this.limit(0n);return Number(base(a)&1n)}
 half(a){let s=slope(a);if(s&1n){this.limit(0n);return base(a)/2n}return lin(base(a)/2n,s/2n)}
}

class Word {
 constructor(b=0,d=0,n=[]){this.b=b;this.d=d;this.n=n}
 clone(){return new Word(this.b,this.d,this.n.slice())}
 static fromInt(x){if(x===0n)return new Word();let b=Number(x&1n),n=[],d0=Number((x^(x>>1n))&1n),e=x^(x>>1n),d=d0;while(e){let k=0n;while(Number(e&1n)===d){k++;e>>=1n;if(e===0n&&d===0)throw Error("trailing zero edge")}n.push(k);d^=1}return new Word(b,d0,n)}
 int(){let b=this.b,x=0n,pos=0n,d=this.d;for(const k of this.n){if(Array.isArray(k))throw Error("symbolic word");for(let i=0n;i<k;i++){if(b)x|=1n<<pos;pos++;b^=d}d^=1}if(b)throw Error("tail not zero");return x}
 drop(g,k){while(g.pos(k)&&this.n.length){let h=this.n[0];if(g.ge(k,h)){this.b^=this.d&&g.parity(h);k=sub(k,h);this.n.shift();this.d^=1}else{this.b^=this.d&&g.parity(k);this.n[0]=sub(h,k);k=0n}}if(!this.n.length){this.b=0;this.d=0}return this}
 frontEdge(g,d,k){if(g.eq(k,0n))return;if(!g.pos(k))throw Error("negative run");if(!this.n.length){if(d===0)return;this.d=d;this.n=[k]}else if(this.d===d)this.n[0]=add(this.n[0],k);else{this.d=d;this.n.unshift(k)}}
 prepend(g,b,d,k){if(g.eq(k,0n))return this;if(!g.pos(k))throw Error("negative prepend");let last=b^(d&&g.parity(sub(k,1n)));this.frontEdge(g,last^this.b,1n);this.frontEdge(g,d,sub(k,1n));this.b=b;if(!this.n.length){if(b!==0)throw Error("invalid all zero");this.d=0}return this}
 bits(g,bs){for(let i=bs.length-1;i>=0;i--)this.prepend(g,bs[i],0,1n);return this}
 peek(g,k){return this.clone().drop(g,BigInt(k)).b}
 pair(g,b){return this.b===b&&this.d===1?g.half(add(this.n[0],1n)):0n}
 run(b){return this.b!==b?0n:!this.n.length?null:this.d===0?add(this.n[0],1n):1n}
 key(){return this.b+"/"+this.d+"/"+this.n.map(n=>n<8n?String(n):"b"+String(n%4n)).join(",")}
 shape(){return this.b+"/"+this.d+"/"+this.n.length}
}

function dstep(g,l,a,r){
 if(!a){
  if(r.b){let k=r.pair(g,1);if(g.pos(k)){l.prepend(g,0,1,mul(k,2n));r.drop(g,mul(k,2n));return [0,mul(k,2n)]}let b=r.peek(g,1);l.prepend(g,0,1,2n);r.drop(g,2n);return [b,2n]}
  let k=l.pair(g,0);l.drop(g,mul(k,2n));r.drop(g,1n).prepend(g,1,0,add(mul(k,2n),2n));
  if(l.b){l.drop(g,1n).prepend(g,0,0,1n);let b=r.b;r.drop(g,1n);return [b,add(4n,mul(k,2n))]}
  if(l.peek(g,2))return [null,add(6n,mul(k,2n))];
  let b=l.peek(g,3),d=l.peek(g,4);l.drop(g,5n);r.bits(g,[1-b,0,1,1]);return [d,add(7n,mul(k,2n))]
 }
 if(r.b){let k=l.pair(g,0);if(g.pos(k)){l.drop(g,mul(k,2n));r.prepend(g,1,1,mul(k,2n));return [1,mul(k,4n)]}let b=l.b,d=l.peek(g,1);l.drop(g,2n);r.bits(g,[1-b,0]);return [d,4n]}
 let k=add(r.clone().drop(g,1n).run(1),1n);l.prepend(g,0,0,k);r.drop(g,k);let b=r.b;r.drop(g,1n).prepend(g,1-b,0,1n);return [1,mul(k,3n)]
}

function goodShape(g,l,a,r){
 if(l.n.length||a||!r.n.length)return null;
 let x=r.clone(),z=x.run(0);if(z===null)return null;
 x.drop(g,z);let p=x.pair(g,1);x.drop(g,mul(p,2n));let m=x.run(1);
 if(g.eq(m,0n)&&g.pos(p)){p=sub(p,1n);m=1n;if(x.n.length)throw Error("pair terminal mismatch");return g.eq(z,0n)||g.eq(z,2n)?[z,p,m]:null}
 if(m===null||g.eq(m,0n))return null;x.drop(g,m);if(x.n.length)return null;
 return g.eq(z,0n)||g.eq(z,2n)&&g.parity(m)===1?[z,p,m]:null
}

function snapshot(l,a,r,index){return {l:l.clone(),a,r:r.clone(),index}}

function deltas(old,l,r){return [l.n.map((v,i)=>v-old.l.n[i]),r.n.map((v,i)=>v-old.r.n[i])]}

function sameDelta(a,b){return a&&b&&a.length===b.length&&a.every((x,i)=>x.length===b[i].length&&x.every((v,j)=>v===b[i][j]))}

function certify(old,l,a,r,delta,period){
 let g=new Guard();
 function lift(w,ds){let ns=w.n.map((v,i)=>lin(v,ds[i]));for(let i=0;i<ns.length;i++){if(!g.pos(ns[i]))throw Error("invalid input");if(ds[i]&1n)g.limit(0n)}return new Word(w.b,w.d,ns)}
 let x=lift(old.l,delta[0]),y=lift(old.r,delta[1]),aa=old.a,cost=0n;
 for(let i=0;i<period;i++){if(g.max===0n)return null;if(goodShape(g,x,aa,y))return null;let [next,c]=dstep(g,x,aa,y);if(next===null)return null;aa=next;cost=add(cost,c)}
 if(aa!==a||x.shape()!==l.shape()||y.shape()!==r.shape())return null;
 function exact(w,cur,ds){return w.n.every((v,i)=>base(v)===cur.n[i]&&slope(v)===ds[i])}
 if(!exact(x,l,delta[0])||!exact(y,r,delta[1])||g.max===0n)return null;
 return {repeats:g.max,cost}
}

function egateRLE(z,k,max=1000000,accelerate=true,saveCert=false){
 if(z<2n||k<4n||z%2n||k%2n)throw Error("invalid even E gate");
 let g=new Guard(),l=new Word().prepend(g,0,1,2n*k).prepend(g,0,0,z),r=new Word().prepend(g,1,0,6n);
 let b=l.peek(g,3),a=l.peek(g,4);l.drop(g,5n);r.bits(g,[1-b,0,1,1]);let t=4n,logical=0n,jumps=0,skipped=0n,attempts=0,history=new Map(),certs=[];
 for(let i=0;i<max;i++){
  let sh=goodShape(g,l,a,r);if(sh)return {shape:sh,t,logical,physical:i,jumps,skipped,attempts,...(saveCert?{certs}:{})};
  if(accelerate){
   let key=a+"|"+l.key()+"|"+r.key(),old=history.get(key);
   if(old){let period=Number(logical-old.index),delta=deltas(old,l,r);
    if(period>0&&period<=96&&sameDelta(old.delta,delta)&&old.period===period){attempts++;let cert=certify(old,l,a,r,delta,period);
     if(cert){let T=cert.repeats;if(saveCert)certs.push({old,delta,period,...cert});if(T===null)return {nonhalt:true,t,logical,physical:i,jumps,skipped,attempts,...(saveCert?{certs}:{})};
      let c=base(cert.cost)*T+slope(cert.cost)*T*(T+1n)/2n;
      l.n=l.n.map((v,j)=>v+T*delta[0][j]);r.n=r.n.map((v,j)=>v+T*delta[1][j]);t+=c;logical+=T*BigInt(period);skipped+=T*BigInt(period);jumps++;history.clear();continue
     }
    }
    let cur=snapshot(l,a,r,logical);cur.delta=delta;cur.period=period;history.set(key,cur)
   }else{if(history.size>20000)history.clear();history.set(key,snapshot(l,a,r,logical))}
  }
  let [next,cost]=dstep(g,l,a,r);if(next===null)return {halt:t+cost,logical,physical:i,jumps,skipped,attempts,...(saveCert?{certs}:{})};a=next;t+=cost;logical++
 }
 return {timeout:max,t,logical,jumps,skipped,attempts,...(saveCert?{certs}:{})}
}

function traceRLE(ref,n=20,max=1000000,start=null){
 let seed=ref.plain(1n,1n),J=start?start.J:seed.J,t=start?start.t:3n+seed.t,rows=[];
 for(let i=0;i<n;i++){
  const row={i:(start?start.i:0)+i,J,t,edges:[]};rows.push(row);
  let o=ref.counter(J);t+=o.t;let g=ref.good(o.shape);t+=g.t;
  while(g.E){let z=egateRLE(...g.E,max);row.edges.push({E:g.E,at:t,...z});if(z.halt)return {rows,halt:t+z.halt};if(z.nonhalt)return {rows,nonhalt:true};if(!z.shape)return {rows,blocked:g.E};t+=z.t;g=ref.good(z.shape);t+=g.t}
  J=g.J
 }
 return {rows,J,t}
}

function stringify(x){return JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v,2)}

function check(ref){
 let g=new Guard(),checks=0;
 for(let i=0;i<2000;i++){
  let x=BigInt((i*1234567+98765)>>>0),y=BigInt((i*3589127+4999)>>>0),a=i%2;
  let l=Word.fromInt(x),r=Word.fromInt(y);if(l.int()!==x||r.int()!==y)throw Error("word encoding");
  let o=ref.step(x,a,y),[aa,t]=dstep(g,l,a,r);
  if(o[0]===null){if(aa!==null||t!==BigInt(o[1]))throw Error("halt mismatch")}
  else if(aa!==o[1]||l.int()!==o[0]||r.int()!==o[2]||t!==BigInt(o[3]))throw Error("step mismatch "+i);checks++
 }
 let gates=0;for(let s=0;s<=3;s++){let r=3n**BigInt(s+1)-1n;for(let h=0n;h<r;h+=2n){
  let E=[2n*r-2n*h-2n,6n+3n*h],x=egateRLE(...E,100000,false),y=egateRLE(...E,100000,true),z=ref.egate(...E,100000);
  if(stringify(x.shape)!==stringify(y.shape)||x.halt!==y.halt||x.t!==y.t||stringify(x.shape)!==stringify(z.shape)||x.halt!==z.halt||x.t!==z.t)throw Error("gate comparison");gates++;
 }}
 const hazard=egateRLE(714n,1116n);if(hazard.halt!==715682n)throw Error("prepared halt");
 const long=egateRLE(22454n,25368n,200000,true),direct=egateRLE(22454n,25368n,1000000,false);
 if(stringify(long.shape)!==stringify(direct.shape)||long.t!==direct.t||long.logical!==direct.logical)throw Error("long gate");
 return {checks,gates,hazard,long}
}

if(require.main===module){const ref=require('./counter_return.js');let m=process.argv[2]||'check';if(m==='check')console.log(stringify(check(ref)));else if(m==='gate')console.log(stringify(egateRLE(BigInt(process.argv[3]),BigInt(process.argv[4]),Number(process.argv[5]||1000000),true,process.argv[6]==='cert')));else if(m==='trace')console.log(stringify(traceRLE(ref,Number(process.argv[3]||20),Number(process.argv[4]||1000000))));else throw Error('mode check | gate z k [max] [cert] | trace [n] [max]');}
module.exports={Guard,Word,dstep,goodShape,certify,egateRLE,traceRLE,check};
