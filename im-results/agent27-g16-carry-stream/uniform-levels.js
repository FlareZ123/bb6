"use strict";
// Canonical full-time transducer cascade, all layers except 0,1 initially zero.
// No dynamic stack/top expansion and no cut/rotation at top births.
// Sparse event format from sparse.js: signed carry offset k=c-2.
function layers({limit=5000000,maxCycle=1000}={}){
 let work=0,peak=0;
 const empty={len:0n,ev:[],tail:0n};
 const str=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
 function append(a,b){
   if(a.len===0n)return b;if(b.len===0n)return a;
   const ev=a.ev.slice();
   for(let i=0;i<b.ev.length;i++){const e=b.ev[i];ev.push({at:e.at+a.len,k:e.k,add:e.add+(i===0?a.tail:0n)});}
   return {len:a.len+b.len,ev,tail:b.tail+(b.ev.length?0n:a.tail)};
 }
 function run(w,x){
   const out=[];let add=0n;
   for(const e of w.ev){
     if(++work>limit)throw Error("event work limit "+work);
     const r=x+e.add+e.k;
     if(r===-2n)throw Error("zero-carry hit inside lift");
     if(r< -2n)throw Error("invalid signed input");
     if(r%2n!==0n){x=(r+9n)/2n;add+=(r+3n)/2n;}
     else{x=r/2n+2n;out.push({at:e.at,k:r/2n-2n,add});add=0n;}
   }
   x+=w.tail;peak=Math.max(peak,out.length);
   return [x,{len:w.len,ev:out,tail:add}];
 }
 function mass(w){return w.ev.reduce((s,e)=>s+e.add+e.k+6n,w.tail);}
 function lift(s,x){
   let p;[x,p]=run(s.p,x);
   if(!s.q.ev.length)return {p,q:{len:s.q.len,ev:[],tail:0n}};
   const seen=new Map(),pieces=[];
   for(let i=0;i<maxCycle;i++){
     if(seen.has(x)){
       let j=seen.get(x),q=empty;
       for(let k=0;k<j;k++)p=append(p,pieces[k]);
       for(let k=j;k<i;k++)q=append(q,pieces[k]);
       if(![1,2,4,5].includes(i-j))throw Error("invalid ordinary multiplier "+(i-j));
       if(mass(q)!==8n*q.len)throw Error("period mass");
       return {p,q};
     }
     seen.set(x,i);let w;[x,w]=run(s.q,x);pieces.push(w);
   }
   throw Error("cycle budget");
 }
 function first(s,x){
   if(s.p.ev.length){const e=s.p.ev[0];return {t:e.at+1n,x:x+e.add,c:e.k+2n};}
   if(s.q.ev.length){const e=s.q.ev[0];return {t:s.p.len+e.at+1n,x:x+s.p.tail+e.add,c:e.k+2n};}
   return null;
 }
 function solve(maxDepth,onLayer=()=>{},onEvent=()=>{}){
   let s={p:empty,q:{len:1n,ev:[{at:0n,k:2n,add:0n}],tail:0n}},eventIndex=0;
   for(let d=0;d<maxDepth;d++){
     const initial=d===0?9n:d===1?10n:0n;
     const f=first(s,initial);
     if(!f){onLayer({depth:d,trap:true,work,peak});return;}
     const u=f.x+f.c,Q=u+2n;
     const info={depth:d,t:f.t,firstState:f.x,firstCarry:f.c,Q,period:s.q.len,periodCarries:s.q.ev.length,prefix:s.p.len,prefixCarries:s.p.ev.length,work,peak};
     onLayer(info);
     if(d>0&&f.x>0n){
       let odd=Q,v=0;while(!(odd&1n)){odd/=2n;v++;}
       onEvent({index:++eventIndex,t:f.t,P:Q-2n,m:d+1,v,odd,hit:odd===1n,work,peak});
       if(odd===1n)return;
     }
     if(u===0n||u===2n)throw Error("unexpected zero carry without preceding top hit: "+str(info));
     s=lift(s,initial);
   }
 }
 return {solve};
}
if(require.main===module){
 const n=Number(process.argv[2]||69),limit=Number(process.env.G16_EVENT_LIMIT||5000000);
 const str=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
 layers({limit}).solve(n,r=>console.error(str(r)),r=>console.log(str(r)));
}
module.exports={layers};
