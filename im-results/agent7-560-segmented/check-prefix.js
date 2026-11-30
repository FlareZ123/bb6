"use strict";
const {nextOdd}=require("./accelerate");
const {nextOddClass,at}=require("./affine");
function prefix(N=1000000) {
 let n=5n,tail=[],cache=new Map(),maxTail=0;
 for(let i=0;i<N;i++){
   let t;
   if(n>=64n){
     const r=n&63n,k=n>>6n,key=tail.join(",")+":"+r;
     let a=cache.get(key);
     if(!a){a=nextOddClass(64n,r,tail);cache.set(key,a)}
     if(!a.a)return {i,terminal:a,n:n.toString(),tail};
     t={n:at(a.a,k),tail:a.tail};
     if(i<128){const b=nextOdd(n,tail);if(t.n!==b.n||t.tail.join(",")!==b.tail.join(","))throw Error("ray mismatch");}
   }else t=nextOdd(n,tail);
   if(!t.n)return {i,terminal:t,n:n.toString(),tail};
   n=t.n;tail=t.tail;maxTail=Math.max(maxTail,tail.length);
 }
 return {N,classes:cache.size,maxTail,nDigits:n.toString().length,tail,nMod64:Number(n&63n)};
}
function residueFreeObstruction(){
 const q=[[[]]],seen=new Set([""]);
 for(let i=0;i<q.length;i++){
   const path=q[i],tail=path[path.length-1];
   for(const n of [101n,103n,105n,107n]){
     const t=nextOdd(n,tail,2000);
     if(t.halt)return {path,tail,n:n.toString()};
     if(!t.n)continue;
     const k=t.tail.join(",");
     if(!seen.has(k)){seen.add(k);q.push([...path,t.tail])}
   }
 }
 return null;
}
if(require.main===module)console.log(JSON.stringify({prefix:prefix(Number(process.argv[2]??1000000)),obstruction:residueFreeObstruction()},null,2));
module.exports={prefix,residueFreeObstruction};
