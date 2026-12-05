"use strict";
// Total credit-limited odd-phase evaluator with exact random access.
// Null limits are genuinely unbounded; optional call budget is only diagnostic.
const T=require("./credit-trace.js"),N=require("./nested-odd.js"),B=require("./borrowed-counters.js");
const min=(a,b)=>a===null?b:b===null?a:a<b?a:b;
const eq=(a,b)=>JSON.stringify(a,(_,v)=>typeof v==="bigint"?String(v):v)===JSON.stringify(b,(_,v)=>typeof v==="bigint"?String(v):v);
const lead=B.leading3;
const bare=G=>B.shiftLead(G,-lead(G));
const isRay=G=>G.length===2&&G[0][0]===2&&G[0][1]===1n&&G[1][0]===0&&G[1][1]===1n;
const stat=()=>({calls:0,wraps:0,wrapped:0n,countdowns:0,raySkips:0,depth:0,budget:Infinity});
function solve(f,G,step,{limit=null,credit=null,stats=stat(),depth=0}={}){
 if(limit!==null&&limit<0n||credit!==null&&credit<0n)throw Error("negative limit");
 stats.depth=Math.max(stats.depth,depth);
 let pieces=[],r=0n,original=G;
 const room=()=>credit===null?null:credit-3n*r+lead(G);
 const remain=()=>limit===null?null:limit-r;
 function add(t){if(!eq(t.at(0n).G,G))throw Error("phase seam");pieces.push(t);G=t.at(t.r).G;r+=t.r}
 function result(kind,terminal=null){
  const trace=pieces.length?T.concat(pieces):T.point(original),p=trace.at(r);
  return {kind,trace,G:terminal?terminal.G:G,n:r+BigInt(kind==="even"),cost:p.cost+(terminal?BigInt(terminal.cost):0n),gates:T.gatesAdd(p.gates,terminal?T.gatesOf(terminal):{}),peak:trace.peakAt(r),lastLeading:lead(G),terminalCost:terminal?BigInt(terminal.cost):0n,terminal};
 }
 while(true){
  const R=room(),L=remain(),n=lead(G);
  if(L!==null&&L===0n)return result("limit");
  if(R!==null&&R<1n)return result("credit");
  if(stats.calls>=stats.budget)return result("budget");
  if(isRay(bare(G))){
   const q=step(f,G);stats.calls++;
   if(!q.G||!eq(q.G,B.shiftLead(G,1n))||Object.keys(T.gatesOf(q)).length)throw Error("ray identity");
   const k=min(L,R===null?null:R/2n);
   if(k===null)return result("ray");
   if(k===0n)return result("credit");
   const start=G,c=BigInt(q.cost);
   add(T.endpointTrace(k,t=>({G:B.shiftLead(start,t),cost:c*t+5n*t*(t-1n),gates:{}})));stats.raySkips++;
   continue;
  }
  const p=N.prefix(G);
  if(p&&p.g===3){
   const cap=min(L===null?null:L/5n,R===null?null:R/9n);
   if(cap===null||cap>0n){
    const child=solve(f,p.U,step,{limit:cap,credit:p.m,stats,depth:depth+1}),k=child.trace.r;
    const remCredit=p.m-3n*k+child.lastLeading;
    const d=remCredit>0n?min(3n,min(L===null?null:L-5n*k,R===null?null:(R-9n*k)/2n)):0n;
    if(k>0n||d>0n){add(T.wrap(child.trace,p.m,n,5n*k+d));stats.wraps++;stats.wrapped+=5n*k;if(child.kind==="budget")return result("budget");continue}
    if(child.kind==="budget")return result("budget");
   }
  }
  if(p){
   const k=min(min(BigInt(p.g),L),R===null?null:R/2n);
   if(k===0n)return result("credit");
   const start=G,tail=N.join([[p.g,p.m-1n]],p.U);
   add(T.endpointTrace(k,t=>t===0n?{G:start,cost:0n,gates:{}}:{G:N.join([[3,n+t],[2,1n],[0,1n],[p.g-Number(t),1n]],tail),cost:t*(10n*n+35n)+5n*t*(t-1n),gates:{}}));stats.countdowns++;continue;
  }
  stats.calls++;
  const q=step(f,G);
  if(!q.G)return result("halt",q);
  if(N.classify(q.G)==="even")return result("even",q);
  if(R!==null&&credit-3n*(r+1n)+lead(q.G)<0n)return result("credit");
  add(T.one(G,q));
 }
}
// Closed-form exact ray-wrapper first event. This uses the common five-block
// transfer followed by the two fixed residual words 2020 and 20320.
function rayWrapper(m){
 if(m<0n)throw Error("negative counter");
 const k=m/2n,e=m%2n;
 return {kind:"even",G:[[2,1n],[0,1n],[3,6n+3n*m],[2,1n]],n:5n*k+5n+2n*e,cost:160n*k*k+(449n+130n*e)*k+291n+220n*e,gates:{},peak:9n*k+8n+3n*e,lastLeading:6n*k+5n+3n*e,terminalCost:60n*k+87n+30n*e};
}
module.exports={solve,stat,rayWrapper};
