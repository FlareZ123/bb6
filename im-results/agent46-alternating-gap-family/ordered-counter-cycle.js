"use strict";
// Guarded affine copyless, order-preserving counter maps and exact cycle acceleration.
const sym=require("./symbolic-gap-transducer.js");
const E=(c=0n,vars=[])=>({c:BigInt(c),vars:[...vars]});
const plus=(a,b)=>E(a.c+b.c,a.vars.concat(b.vars));
const shift=(e,c)=>E(e.c+BigInt(c),e.vars);
const value=(e,x)=>e.vars.reduce((v,j)=>v+x[j],e.c);
const subst=(e,M)=>e.vars.reduce((a,j)=>plus(a,M[j]),E(e.c));
const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
const shape=T=>JSON.stringify(T);
function checkGuard(g,x){const v=value(g.e,x);return (g.lo===null||v>=g.lo)&&(g.hi===null||v<=g.hi)}
function valid(C,x){return x.every(v=>v>=0n)&&C.guards.every(g=>checkGuard(g,x))}
function apply(C,x){return C.map.map(e=>value(e,x))}
function ordered(M,n){
  const dest=Array(n).fill(-1);
  for(let i=0;i<M.length;i++)for(const j of M[i].vars){
    if(j<0||j>=n||dest[j]>=0)throw Error("noncopyless update");
    dest[j]=i;
  }
  let prev=-1;
  for(const i of dest)if(i>=0){if(i<prev)throw Error("reordered variable");prev=i}
  return dest;
}
function fromRLE(G){
  const T=[],x=[];
  for(const [gg,nn] of G){
    const g=BigInt(gg),n=BigInt(nn);
    if(g<0n||n<0n)throw Error("negative input");
    if(n===0n)continue;
    if(g===3n&&n>=2n){T.push({kind:"run",id:x.length});x.push(n-2n);continue}
    if(n>100000n)throw Error("non-3 skeleton expansion cap");
    for(let i=0;i<Number(n);i++){
      if(g>=13n){T.push({kind:"high",id:x.length});x.push(g-13n)}
      else T.push(Number(g));
    }
  }
  return {T,x};
}
function toRLE(T,x){return sym.expandRLE(T,x,true)}
function guardedStep(f,T,x){
  const paths=sym.symbolic(f,T);
  if(!paths.length)return {halt:true};
  const p=paths[0],H=[],map=[],guards=[];
  const guard=(e,lo,hi)=>guards.push({e,lo,hi});
  let run=E();
  function newVar(kind,e){H.push({kind,id:map.length});map.push(e)}
  function flush(){
    const n=value(run,x);
    if(n<0n)throw Error("negative run");
    if(n<=1n){guard(run,n,n);if(n)H.push(3)}
    else{guard(run,2n,null);newVar("run",shift(run,-2n))}
    run=E();
  }
  for(const a of p.atoms){
    if(a===3){run=shift(run,1n);continue}
    if(typeof a!=="number"&&a.kind==="run"){run=plus(run,E(a.base,[a.id]));continue}
    flush();
    if(typeof a==="number")H.push(a);
    else if(a.kind==="high"){
      const e=E(a.base,[a.id]),g=value(e,x);
      if(g>=13n){guard(e,13n,null);newVar("high",shift(e,-13n))}
      else{guard(e,g,g);H.push(Number(g))}
    }else throw Error("bad output atom");
  }
  flush();
  const C={from:T,to:H,map,guards,odd:p.odd};
  ordered(map,x.length);
  if(!valid(C,x))throw Error("selected guard false");
  const y=apply(C,x);
  if(y.some(v=>v<0n))throw Error("negative output counter");
  return {halt:false,C,T:H,x:y,odd:p.odd};
}
function identity(T,n){
  return {from:T,to:T,map:Array.from({length:n},(_,i)=>E(0n,[i])),guards:[],odd:true};
}
function compose(A,B){
  if(shape(A.to)!==shape(B.from))throw Error("shape mismatch");
  const map=B.map.map(e=>subst(e,A.map)),guards=A.guards.concat(B.guards.map(g=>({...g,e:subst(g.e,A.map)})));
  // A.from's variable IDs are consecutive, including no-variable controls.
  ordered(map,A.from.filter(a=>typeof a!=="number").length);
  return {from:A.from,to:B.to,map,guards,odd:A.odd&&B.odd};
}
function cycle(trace){
  if(!trace.length)throw Error("empty cycle");
  let C=trace[0];for(let i=1;i<trace.length;i++)C=compose(C,trace[i]);
  if(shape(C.from)!==shape(C.to))throw Error("noncycle");
  return C;
}
// On a fixed ordered copyless control cycle A*x+b, A^(d+1)=A^d.
// Guard values are arithmetic progressions after at most d iterations.
function repeatCycle(C,x,limit=null){
  if(shape(C.from)!==shape(C.to)||C.map.length!==x.length)throw Error("noncycle");
  ordered(C.map,x.length);
  if(limit!==null){limit=BigInt(limit);if(limit<0n)throw Error("negative limit")}
  let count=0n,y=x.slice();
  while(count<BigInt(x.length)&&(limit===null||count<limit)){
    if(!valid(C,y))return {count,x:y,infinite:false,transient:count};
    y=apply(C,y);count++;
  }
  if(limit!==null&&count===limit)return {count,x:y,infinite:false,transient:count};
  if(!valid(C,y))return {count,x:y,infinite:false,transient:count};
  const transient=count,drift=apply(C,y).map((v,i)=>v-y[i]);
  let cap=null;
  function bound(n){if(n<0n)throw Error("negative guard cap");if(cap===null||n<cap)cap=n}
  const gs=C.guards.concat(y.map((_,i)=>({e:E(0n,[i]),lo:0n,hi:null})));
  for(const g of gs){
    const b=value(g.e,y),v=g.e.vars.reduce((a,i)=>a+drift[i],0n);
    if(v>0n&&g.hi!==null)bound((g.hi-b)/v+1n);
    if(v<0n&&g.lo!==null)bound((b-g.lo)/(-v)+1n);
  }
  const infinite=cap===null;
  if(limit!==null)bound(limit-count);
  if(cap===null)return {count,x:y,infinite:true,transient,drift};
  y=y.map((v,i)=>v+cap*drift[i]);
  return {count:count+cap,x:y,infinite,transient,drift};
}
function drive(f,G,opts={}){
  const oddOnly=opts.oddOnly!==false,maxDirect=opts.maxDirect??20000,maxCycle=opts.maxCycle??2000;
  const limit=opts.limit===undefined?null:BigInt(opts.limit);
  let {T,x}=fromRLE(G),r=0n,direct=0,skips=0,skipped=0n,seen=new Map(),history=[],witness=null;
  const done=(stop,extra={})=>({stop,returns:r,G:toRLE(T,x),direct,skips,skipped,...extra});
  while(direct<maxDirect&&(limit===null||r<limit)){
    const k=shape(T),prev=seen.get(k);
    if(prev&&history.length-prev.at<=maxCycle&&history.length>prev.at){
      const p=history.length-prev.at,C=cycle(history.slice(prev.at));
      if(!valid(C,prev.x)||!eq(apply(C,prev.x),x))throw Error("cycle replay mismatch");
      const cap=limit===null?null:(limit-r)/BigInt(p);
      const q=repeatCycle(C,x,cap);
      if(q.infinite)return done("infinite",{witness:{period:p,C,x,transient:q.transient,drift:q.drift}});
      if(q.count){
        x=q.x;r+=q.count*BigInt(p);skips++;skipped+=q.count*BigInt(p);
        witness={period:p,repeats:q.count,drift:q.drift};
        seen=new Map();history=[];
        continue;
      }
    }
    seen.set(k,{at:history.length,x:x.slice()});
    const q=guardedStep(f,T,x);direct++;
    if(q.halt)return done("halt",{lastSkip:witness});
    if(oddOnly&&!q.odd)return done("even",{next:toRLE(q.T,q.x),lastSkip:witness});
    history.push(q.C);T=q.T;x=q.x;r++;
    // Bound trace storage, never alter semantics.
    if(history.length>2*maxCycle){history=[];seen=new Map()}
  }
  return done(limit!==null&&r===limit?"limit":"budget",{lastSkip:witness});
}
function test(){
  const receipt=[];
  for(const f of sym.variants){
    const k=10n**60n+7n;
    const G=[[2n,1n],[0n,1n],[3n,9n*k+1n],[2n,1n],[0n,1n],[3n,2n*k],[2n,1n],[0n,1n]];
    const a=drive(f,G,{maxDirect:3000});
    if(a.stop!=="halt"||a.returns!==25n*k+5n)throw Error(f+" diagonal failed: "+a.stop+" "+a.returns);
    const H=G.map(([g,n],i)=>[g,i===5?n+2n:n]);
    const b=drive(f,H,{maxDirect:3000});
    if(b.stop!=="even"||b.returns!==25n*k+5n)throw Error(f+" off-diagonal failed: "+b.stop+" "+b.returns);
    receipt.push({f,diagonal:{direct:a.direct,skips:a.skips,skipped:String(a.skipped)},offDiagonal:{direct:b.direct,skips:b.skips,skipped:String(b.skipped)}});
  }
  return receipt;
}
if(require.main===module)console.log(JSON.stringify(test(),null,2));
module.exports={E,value,subst,ordered,valid,apply,fromRLE,toRLE,guardedStep,identity,compose,cycle,repeatCycle,drive,test};
