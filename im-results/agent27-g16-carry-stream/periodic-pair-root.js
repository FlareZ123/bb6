"use strict";
const {sparseG16}=require("./sparse");
const {classifyFast,firstEvenFast}=require("./periodic-pair-fast");
// Include one complete copy of the repeating sparse word in the transient.
// The next copy begins with exactly the periodic trailing addition sum.
function normalize(s){
 let pre=[],per=[],pending=0n;
 function pass(w,out){for(const e of w.ev){out.push(pending+e.add+e.k+6n);pending=0n}pending+=w.tail}
 pass(s.p,pre);if(!s.q.ev.length)return {pre,per};
 pass(s.q,pre);pass(s.q,per);return {pre,per};
}
function run(n=35,limit=5000000){
 const rows=[],events=[];
 sparseG16({limit,onPair:({i,s,x,t})=>{
   const {pre,per}=normalize(s);
   if(!per.length){rows.push({birth:i,x,t,p:pre.length,N:0,finite:true});return}
   const o=classifyFast(pre,per),k=firstEvenFast(pre,per,x);
   rows.push({birth:i,x,t,p:pre.length,N:per.length,K:o.K,k,
     candidates:o.candidates.map(a=>[a.k,a.j]),
     actualAllowed:k!==null&&o.candidates.some(a=>a.k===BigInt(k))});
 }}).solve(n,e=>events.push(e));
 return {events:events.length,drivers:rows.length,
   empty:rows.filter(r=>!r.finite&&r.candidates.length===0).length,
   actualAllowed:rows.filter(r=>r.actualAllowed).length,
   largestN:Math.max(...rows.map(r=>r.N)),largestK:Math.max(...rows.map(r=>r.K??0)),
   totalK:rows.reduce((a,b)=>a+(b.K??0),0),rows};
}
if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]||35),Number(process.argv[3]||5000000)),(_,v)=>typeof v==="bigint"?v.toString():v,2));
module.exports={run,normalize};
