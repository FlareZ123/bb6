"use strict";
const {indexWord}=require("./prefix-affine.js");
const {phase}=require("./mass-sieve.js");
// Exact one-level lookahead for a periodic input word and ordinary state.
// Absorbing top starts at xTop; no output word needs to be materialized.
function lookahead(w,x0,xTop){
 if(!w.ev.length||x0<2n||xTop<1n)throw Error("domain");
 // One period map is bounded by floor(x/2)+K; includes trailing addition.
 const K=w.ev.reduce((s,e)=>s+e.add+e.k+11n,w.tail);
 const X=x0>2n*K?x0:2n*K,idx=indexWord(w,X);
 const states=[],seen=new Map();let x=x0;
 while(!seen.has(x)){
   if(states.length>=1000)throw Error("cycle budget");
   seen.set(x,states.length);states.push(x);x=idx.end(x);
 }
 const start=seen.get(x),d=states.length-start;
 if(![1,2,4,5].includes(d))throw Error("period multiplier");
 const L=w.ev.reduce((s,e)=>s+e.add+e.k+6n,w.tail);
 const M=BigInt(d)*L;
 let a=0,b=0,z=M;
 while(z%2n===0n){a++;z/=2n;}
 while(z%5n===0n){b++;z/=5n;}
 if(z!==1n)throw Error("mass not 2^a*5^b");
 const H=1n<<BigInt(a);
 let q0=xTop-2n,transientHits=0,low=0,high=0,blocked5=0,targets=0,firstHigh=null,firstLow=null;
 for(let j=0;j<states.length;j++){
   const y=states[j],end=q0+idx.flux(w.ev.length,y);
   // low powers and transient powers can occur only in this interval.
   for(let q=1n;q<=end&&(j<start||q<H);q*=2n){
     if(q<=q0)continue;targets++;
     if(idx.locate(q-q0,y)!==null){
       if(j<start)transientHits++;
       else{low++;if(firstLow===null)firstLow=q;}
     }
   }
   if(j>=start){
     let q=(q0/H+1n)*H;
     if(q0<0n)q=0n;
     for(;q<=end;q+=H){
       if(q<=0n)continue;targets++;
       if(idx.locate(q-q0,y)!==null){
         if(b&&q%5n===0n)blocked5++;
         else{high++;if(firstHigh===null)firstHigh=q;}
       }
     }
   }
   q0=end;
 }
 return {start,d,a,b,low,high,blocked5,transientHits,targets,firstLow,firstHigh,states,periodMass:M};
}
function direct(w,x,xTop){
 let seen=new Map(),pieces=[],starts=[],q0=xTop-2n;
 while(!seen.has(x)){
   seen.set(x,pieces.length);starts.push(x);
   const vals=[];for(const e of w.ev){
     let u=x+e.add+e.k+2n,odd=u%2n;
     x=odd?(u+7n)/2n:u/2n+1n;
     q0+=odd?x-3n:x+2n;
     if(!odd)vals.push(q0);
   }
   x+=w.tail;pieces.push(vals);
 }
 const start=seen.get(x),d=pieces.length-start,M=BigInt(d)*w.ev.reduce((s,e)=>s+e.add+e.k+6n,w.tail);
 let a=0,b=0,z=M;while(z%2n===0n){a++;z/=2n;}while(z%5n===0n){b++;z/=5n;}
 if(z!==1n)throw Error("mass factors");
 let low=0,high=0,blocked5=0,transientHits=0;
 for(let i=0;i<pieces.length;i++)for(const q of pieces[i]){
   if(i<start){if(q>0n&&(q&(q-1n))===0n)transientHits++;}
   else{const p=phase(q,a,b);low+=+p.low;high+=+p.high;blocked5+=+p.blocked5;}
 }
 return {start,d,a,b,low,high,blocked5,transientHits};
}
function test(){
 let seed=27183n;const rand=n=>{seed=(seed*48271n)%2147483647n;return seed%n;};
 for(let t=0;t<2000;t++){
   const L=8n*(2n**rand(10n))*(5n**rand(4n));let left=L,ev=[];
   const N=Number(rand(50n)+1n);
   for(let j=0;j<N&&left>=4n;j++){
     const f=left<200n?left:200n, v=4n+rand(f-3n),add=rand(v-3n);
     ev.push({add,k:v-add-6n});left-=v;
   }
   const w={ev,tail:left},x=2n+rand(L),top=1n+rand(3n*L);
   const a=lookahead(w,x,top),b=direct(w,x,top);
   for(const k of Object.keys(b))if(a[k]!==b[k])throw Error("mismatch "+k+" "+t);
 }
 return {tests:2000,seed:String(seed)};
}
module.exports={lookahead,direct,test};
if(require.main===module)console.log(JSON.stringify(test()));
