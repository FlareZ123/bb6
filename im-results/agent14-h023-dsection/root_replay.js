"use strict";
const min=(a,b)=>a<b?a:b
const odd=n=>Number(n&1n)
const chunk=(b,s,n)=>({b,s,n:BigInt(n)})
const lastBit=c=>c.b^(c.s&&odd(c.n-1n))
const BOUNDARY=Symbol('open tape boundary');
function normalize(ch,trim=true){
 const out=[];
 for(const raw of ch){
  if(raw.n<=0n)continue;
  const c={...raw};const p=out.at(-1);
  if(p){
   let s=p.n===1n?(c.n===1n?p.b^c.b:c.s):p.s;
   if((p.n===1n||p.s===s)&&(c.n===1n||c.s===s)&&((p.b^(s&&odd(p.n)))===c.b)){
    p.s=s;p.n+=c.n;continue;
   }
  }
  out.push(c);
 }
 while(trim&&out.length&&lastBit(out.at(-1))===0){
  let c=out.at(-1);if(c.s===0||c.n===1n)out.pop();else{c.n--;break}
 }
 return out;
}
class Word {
 constructor(ch=[],open=false){this.open=open;this.ch=normalize(ch,!open)}
 clone(){return new Word(this.ch,this.open)}
 empty(){return this.ch.length===0}
 len(){return this.ch.reduce((s,c)=>s+c.n,0n)}
 first(){if(this.open&&!this.ch.length)throw BOUNDARY;return this.ch[0]?.b??0}
 bit(i){i=BigInt(i);for(let c of this.ch){if(i<c.n)return c.b^(c.s&&odd(i));i-=c.n}if(this.open)throw BOUNDARY;return 0}
 pop(n){n=BigInt(n);while(n>0n&&this.ch.length){let c=this.ch[0];if(n>=c.n){n-=c.n;this.ch.shift()}else{c.b^=c.s&&odd(n);c.n-=n;n=0n}}if(n&&this.open)throw BOUNDARY;return this}
 pre(...ch){this.ch=normalize([...ch,...this.ch],!this.open);return this}
 read(){let b=this.first();this.pop(1n);return b}
 prefix(b,s,pad=false){
  let n=0n,exp=b;
  for(let c of this.ch){if(c.b!==exp)return n;if(c.n>1n&&c.s!==s)return n+1n;n+=c.n;exp^=s&&odd(c.n)}
  if(this.open)throw BOUNDARY;
  if(pad&&exp===0){if(s===0)return null;n++}
  return n
 }
 toInt(){let x=0n,i=0n;for(let c of this.ch){if(c.n>100000n)throw Error("too big");for(let j=0n;j<c.n;j++,i++)if(c.b^(c.s&&odd(j)))x|=1n<<i}return x}
 static ofInt(x){const ch=[];while(x){ch.push(chunk(Number(x&1n),0,1n));x>>=1n}return new Word(ch)}
}
function U(p,m){return new Word([chunk(1,1,2n*p),chunk(1,0,m)])}
function unary(w){if(w.empty()||w.first()!==1)return null;let n=w.prefix(1,1),p=(n-1n)/2n;if(n%2n!==1n)return null;let tail=w.clone().pop(2n*p),m=tail.len();if(m===0n||tail.prefix(1,0)!==m)return null;return [p,m]}
function good(w){let u=unary(w);if(u)return [0,...u];if(w.prefix(0,0)===2n){u=unary(w.clone().pop(2n));if(u&&odd(u[1]))return [1,...u]}return null}
function E(l,r){let n=l.prefix(0,1,true)/2n;l.pop(2n*n);r.pre(chunk(1,0,2n*n));let t=2n*n;if(l.first()){l.pop(1n).pre(chunk(0,0,1n));return {l,a:r.read(),r,t:t+1n,rule:"e1"}}
 if(l.bit(1n)===0&&l.bit(2n)===1)return {halt:true,t:t+3n,rule:"e001"};
 let b=l.bit(3n),d=l.bit(4n);l.pop(5n);r.pre(chunk(1-b,0,1n),chunk(0,0,1n),chunk(1,0,2n));return {l,a:d,r,t:t+4n,rule:"e000"}
}
// Z block rules: arbitrary left tail after at least twelve zeros.
// These compose the same Double.lean sweeps, but retain the untouched left tail.
function zeroFront(l,r){
 const z=l.prefix(0,0);
 if(z<12n)return null;
 const g=good(r);
 if(!g)return null;
 const [e,p,m]=g;
 if(!e){
  if(m===1n){l.pop(5n);return {l,a:0,r:U(1n,2n*p+6n),t:4n*p+11n,rule:"Zsingle"}}
  if(m===2n){const s=dbl(p);l.pop(1n);return {l,a:0,r:rootWord(s.g),t:2n*p+2n+s.t,rule:"Zdouble"}}
  return null;
 }
 if(odd(p)){
  let t=31n+14n*((p+1n)/2n);
  if(m===1n){const s=dbl(p+4n);l.pop(8n);return {l,a:0,r:rootWord(s.g),t:t+s.t,rule:"ZextraOddDouble"}}
  l.pop(9n);return {l,a:0,r:U(p+6n,m-1n),t:t+4n*(p+5n)+4n,rule:"ZextraOdd"};
 }
 let k=p+4n,t=31n+7n*p;
 if(m===1n){l.pop(12n);return {l,a:0,r:U(1n,2n*k+8n),t:t+2n*k+25n,rule:"ZextraEvenOne"}}
 l.pop(7n).pre(chunk(0,0,m-1n),chunk(0,1,2n*k));
 let s=E(l,new Word([chunk(1,0,6n)]));s.t+=t+3n*m+18n;s.rule="ZextraEven/"+s.rule;return s;
}
// Consume a complete 10-prefix ending before a zero, with arbitrary left suffix.
function altFront(l,r){
 const u=unary(r);
 if(!u||!odd(u[1])||!l.first())return null;
 const n=l.prefix(1,1,true)/2n;
 if(n===0n||l.bit(2n*n)!==0)return null;
 const s=counter(n-1n,u[0],u[1]);
 l.pop(2n*n);
 return {l,a:0,r:rootWord(s.g),t:s.t,rule:"altFront"};
}
function advance(l,a,r){
 if(!a){
  if(l.ch.length&&l.ch[0].b===1){const s=altFront(l,r);if(s)return s}
  if(l.ch.length&&l.ch[0].b===0&&l.ch[0].s===0&&l.ch[0].n>=12n){let s=zeroFront(l,r);if(s)return s}
  // Exact D0 transfer: 101 (10)^(2n) v -> 101 v, pushing (01)^(2n) on the left.
 if(r.first()===1&&r.bit(1n)===0&&r.bit(2n)===1){
  let n=r.clone().pop(3n).prefix(1,1,true)/4n;
  if(n>0n){r.pop(3n+4n*n).pre(chunk(1,1,3n));l.pre(chunk(0,1,4n*n));return {l,a:0,r,t:14n*n,rule:"transferD0"}}
 }
 let u=unary(r), tail=null;
  if(!u&&r.first()){
    const n=r.prefix(1,1);
    if(n%2n===1n){
      const p=(n-1n)/2n,w=r.clone().pop(2n*p),m=w.prefix(1,0);
      if(m>=3n){u=[p,m];tail=w.pop(m)}
    }
  }
  const front=(p,m)=>tail?tail.clone().pre(chunk(1,1,2n*p),chunk(1,0,m)):U(p,m);
  if(u){
   let [p,m]=u;
   if(m>=3n){
    let z=l.prefix(0,0);let n=min(z/2n,(m-1n)/2n);
    if(n>0n){l.pop(2n*n);return {l,a:0,r:front(p+2n*n,m-2n*n),t:n*(6n*p+10n)+6n*n*(n-1n),rule:"zeroBatch"}}
    n=min(l.prefix(1,1,true)/4n,(m-1n)/2n);
    if(n>0n){l.pop(4n*n);return {l,a:0,r:front(p+3n*n,m-2n*n),t:n*(6n*p+18n)+9n*n*(n-1n),rule:"altBatch"}}
   }else if(m===1n&&l.first()===1&&l.bit(1n)===0){
    l.pop(2n);return {l,a:0,r:U(1n,2n*p+3n),t:4n*p+12n,rule:"reset"}
   }
  }
  if(r.first()){
   let k=r.prefix(1,1,true)/2n;if(k>0n){r.pop(2n*k);l.pre(chunk(0,1,2n*k));return {l,a:0,r,t:2n*k,rule:"rightSweep"}}
   r.pop(1n);a=r.read();l.pre(chunk(0,1,2n));return {l,a,r,t:2n,rule:"d01"}
  }
  r.pop(1n).pre(chunk(1,0,2n));let s=E(l,r);s.t+=3n;s.rule="d00/"+s.rule;return s;
 }
 if(r.first()){
  let k=l.prefix(0,1,true)/2n;if(k>0n){l.pop(2n*k);r.pre(chunk(1,1,2n*k));return {l,a:1,r,t:4n*k,rule:"leftSweep"}}
  let b=l.read(),d=l.read();r.pre(chunk(1-b,0,1n),chunk(0,0,1n));return {l,a:d,r,t:4n,rule:"d11"}
 }
 r.pop(1n);let k=r.prefix(1,0);r.pop(k+1n).pre(chunk(1,0,1n));l.pre(chunk(0,0,k+1n));return {l,a:1,r,t:3n*(k+1n),rule:"zeroCross"}
}
const episodeCache=new Map();
const cacheStats={hit:0,miss:0,skipped:0,ops:0,levels:[]};
function wordKey(ch){return ch.map(c=>[c.b,c.s,c.n].join(':')).join(',')}
function episode(l,a,r,depth,limit=10000){
 let t=0n,ops=0;
 while(ops<limit&&!l.empty()){
  let prevL=l.clone(),prevR=r.clone(),prevA=a;
  let s;
  try{s=depth>0?cachedAdvance(l,a,r,depth):advance(l,a,r)}catch(e){if(e!==BOUNDARY)throw e;return {l:prevL.ch,a:prevA,r:prevR.ch,t,ops}}
  t+=s.t;ops++;
  if(s.halt)return {halt:true,t,ops};
  ({l,a,r}=s);
 }
 return {l:l.ch,a,r:r.ch,t,ops};
}
function cachedAdvance(l,a,r,depth=8){
 if(l.ch.length>=2&&r.len()<=10n**BigInt(3+depth*3)){
  let n=0n,k=0;
  while(k<Math.min(3+depth*3,l.ch.length-1)&&n+l.ch[k].n<=10n**BigInt(3+depth*3)){n+=l.ch[k].n;k++}
  if(k){
   let ch=l.ch.slice(0,k),tail=l.ch.slice(k),key=depth+'|'+a+'|'+wordKey(ch)+'|'+wordKey(r.ch),ep=episodeCache.get(key);
   if(ep)cacheStats.hit++;else{
    cacheStats.miss++;
    ep=episode(new Word(ch,true),a,r.clone(),depth-1);
    if(episodeCache.size<200000)episodeCache.set(key,ep);
   }
   if(ep.ops){
    cacheStats.ops+=ep.ops;
    cacheStats.skipped+=ep.ops-1;
    if(ep.halt)return {halt:true,t:ep.t,rule:"episode",ops:ep.ops};
    return {l:new Word([...ep.l,...tail],l.open),a:ep.a,r:new Word(ep.r),t:ep.t,rule:"episode",ops:ep.ops};
   }
  }
 }
 return advance(l,a,r);
}
function edge(z,k,cap=100000,trace=null){
 let s=E(new Word([chunk(0,0,z),chunk(0,1,2n*k)]),new Word([chunk(1,0,6n)])),t=s.t,i=1;
 while(!s.halt){
  if(trace)trace(i,s,t);
  if(!s.a&&s.l.empty()){let g=good(s.r);if(g)return {g,t,i}}
  if(i>=cap)return {cap:true,t,i,state:s};
  s=cachedAdvance(s.l,s.a,s.r);t+=s.t;i++;
 }
 return {halt:true,t,i}
}
function counter(j,p,m){
 let t=0n;
 while(true){
  if(m===1n){t+=4n*p+12n;m=2n*p+3n;p=1n;if(j===0n)return {g:[0,p,m],t};j--;continue}
  let n=min(j/2n,(m-1n)/2n);
  if(n>0n){t+=n*(6n*p+18n)+9n*n*(n-1n);j-=2n*n;p+=3n*n;m-=2n*n;continue}
  if(j===0n)return {g:[1,p+1n,m-2n],t:t+6n*p+10n};
  if(j===1n)return {g:[0,p+3n,m-2n],t:t+6n*p+18n};
  throw Error("counter invariant");
 }
}
function dbl(k){if(k===0n)return {g:[0,1n,5n],t:23n};let s=counter(k-1n,1n,5n);s.t+=23n;return s}
function rootAdvance(g,cap=100000,trace=null){
 let [z,p,m]=g,t=0n;
 if(!z){
  let n=(m-1n)/2n;t=n*(6n*p+10n)+6n*n*(n-1n);p+=2n*n;m-=2n*n;
  if(m===1n)return {g:[0,1n,2n*p+6n],t:t+4n*p+11n,i:0};
  let s=dbl(p);s.t+=t+2n*p+2n;s.i=0;return s;
 }
 if(odd(p)){
  let i=(p-1n)/2n;t=23n+8n+14n*(i+1n);
  if(m===1n){let s=dbl(p+4n);s.t+=t;s.i=0;return s}
  let k=p+5n;return {g:[0,k+1n,m-1n],t:t+4n*k+4n,i:0}
 }
 let k=p+4n,i=p/2n;t=23n+8n+14n*i;
 if(m===1n)return {g:[0,1n,2n*k+8n],t:t+2n*k+25n,i:0}
 let s=edge(m-1n,k,cap,trace);s.t+=t+3n*m+18n;return s;
}
const literal="1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB"
const T=[[1,1,-1],[4,1,-1],[2,0,-1],null,[3,1,-1],[3,0,-1],[4,1,1],[5,0,1],[0,1,-1],[3,0,1],[2,1,1],[1,1,-1]].map(t=>t&&[t[0],BigInt(t[1]),t[2]])
function prim(c,n){for(let i=0n;i<n;i++){let {q,a,l,r}=c,tr=T[2*q+a];if(!tr)return {halt:true,t:i+1n};let [p,w,d]=tr;c=d===1?{q:p,a:Number(r&1n),l:2n*l+w,r:r>>1n}:{q:p,a:Number(l&1n),l:l>>1n,r:2n*r+w}}return c}
function rootWord(g){let [z,p,m]=g,w=U(p,m);if(z)w.pre(chunk(0,0,2n));return w}
function check(s,c,label){let v=prim(c,s.t);if(s.halt){if(!v.halt||v.t!==s.t)throw Error("halt "+label+" "+JSON.stringify(v,(_,x)=>typeof x==="bigint"?String(x):x));return}
 if(v.halt||v.q!==3||v.a!==s.a||v.l!==s.l.toInt()||v.r!==s.r.toInt())throw Error("mismatch "+label+" "+JSON.stringify({s:{a:s.a,l:s.l.toInt(),r:s.r.toInt(),t:s.t},v},(_,x)=>typeof x==="bigint"?String(x):x));
}
function selftest(){
 let rng=123456789;function rand(){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng}
 for(let i=0;i<2000;i++){
  let l=BigInt(rand()&65535),r=BigInt(rand()&65535),a=rand()&1,c={q:3,l,a,r};check(advance(Word.ofInt(l),a,Word.ofInt(r)),c,"random "+i)
 }
 let count=0;
 for(let z=0;z<2;z++)for(let p=0;p<35;p++)for(let m=1;m<=31;m++){
  if(z&&m%2===0)continue;let g=[z,BigInt(p),BigInt(m)],s=rootAdvance(g,10000),c={q:3,l:0n,a:0,r:rootWord(g).toInt()};if(s.cap)throw Error("cap in small test");
  if(s.halt)check(s,c,"root "+g);else check({l:new Word(),a:0,r:rootWord(s.g),t:s.t},c,"root "+g);count++;
 }
 return count;
}
const json=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v)
function replay(limit=1000,cap=100000,log=()=>{},trace=null){
 let g=[0,1n,1n],t=3n,total=0,seen=new Map(),edges=0;
 for(let j=0;j<limit;j++){
  let key=g.join(",");if(seen.has(key))return {cycle:j,old:seen.get(key),g,t};seen.set(key,j);
  let s=rootAdvance(g,cap,trace?((i,x,dt)=>trace(j,i,x,dt)):null);t+=s.t;total+=s.i||0;if(s.i)edges++;
  if(s.halt)return {halt:true,j,input:g,t,edgeOps:s.i,total,edges};
  if(s.cap)return {cap:true,j,input:g,t,edgeOps:s.i,total,edges,state:s.state};
  log({j,input:g,g:s.g,t,ops:s.i});g=s.g;
 }
 return {done:limit,g,t,total,edges}
}

module.exports={Word,chunk,U,unary,good,E,advance,edge,counter,dbl,rootAdvance,prim,rootWord,selftest,replay,json};
if(require.main===module){if(process.argv.includes('--check')) console.log('primitive root tests:',selftest()); else console.log(json(replay(Number(process.argv[2]||1000),Number(process.argv[3]||100000),x=>console.log(json(x)))));}
