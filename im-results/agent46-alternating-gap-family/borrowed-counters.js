"use strict";
const {join,prefix,classify}=require("./nested-odd.js");
const min=(a,b)=>a<b?a:b;
function leading3(G){return G[0]?.[0]===3?G[0][1]:0n}
function shiftLead(G,h){
 const n=leading3(G),k=n+h;
 if(k<0n)throw Error("negative shifted leading run");
 return join([[3,k]],n?G.slice(1):G);
}
function addGates(dst,src){for(const [k,v] of Object.entries(src))dst[k]=(dst[k]||0n)+v}
// Prefix of odd returns, with optional signed leading-run borrowing budget B.
// For each executed j<r, B-3*j+leading3(G_j)>=1;
// at the returned endpoint, B-3*r+leading3(G_r)>=0.
// B=null has no such restriction.
function oddPrefixBorrow(f,G,L,step,stats,B=null,depth=0){
 let r=0n,cost=0n,gates={};stats.depth=Math.max(stats.depth,depth);
 const done=stop=>({G,r,cost,gates,stop});
 while(r<L){
  if(stats.calls>=stats.budget)return done("budget");
  const n=leading3(G),room=B===null?null:B-3n*r+n;
  if(room!==null&&room<1n)return done("deficit");
  const p=prefix(G);
  if(p&&p.g===3&&L-r>=5n){
   let cap=(L-r)/5n;if(room!==null)cap=min(cap,room/9n);
   if(cap>0n){
    const inner=oddPrefixBorrow(f,p.U,cap,step,stats,p.m,depth+1),k=inner.r;
    if(k){
     G=join([[3,p.n+6n*k],[2,1n],[0,1n]],shiftLead(inner.G,p.m-3n*k));
     r+=5n*k;cost+=inner.cost+k*(50n*p.n+10n*p.m+254n)+135n*k*(k-1n);
     addGates(gates,inner.gates);stats.wraps++;stats.wrapped+=5n*k;
     if(inner.stop==="budget")return done("budget");
     continue;
    }
    if(inner.stop==="budget")return done("budget");
   }
  }
  if(p){
   let k=min(BigInt(p.g),L-r);if(room!==null)k=min(k,room/2n);
   if(!k)return done("deficit");
   const tail=join([[p.g,p.m-1n]],p.U);
   G=join([[3,p.n+k],[2,1n],[0,1n],[p.g-Number(k),1n]],tail);
   cost+=10n*p.n*k+5n*k*(k-1n)+35n*k;r+=k;stats.countdowns++;continue;
  }
  stats.calls++;const q=step(f,G),kind=classify(q.G);
  if(kind!=="odd")return done(kind);
  if(B!==null&&B-3n*(r+1n)+leading3(q.G)<0n)return done("deficit");
  G=q.G;r++;cost+=q.cost;
  if(q.gates)addGates(gates,q.gates);else if(q.gate!==null)gates[q.gate]=(gates[q.gate]||0n)+1n;
 }
 return done("limit");
}
function driveBorrow(f,target,step,budget=1000000,maxEven=1000000){
 let G=[[2,1n],[0,1n],[2,1n]],n=0n,cost=32n,gates={},even=0,halt=false;
 const stats={calls:0,budget,depth:0,wraps:0,wrapped:0n,countdowns:0};
 while(n<target&&even<maxEven&&stats.calls<budget){
  const r=oddPrefixBorrow(f,G,target-n,step,stats);
  G=r.G;n+=r.r;cost+=r.cost;addGates(gates,r.gates);
  if(r.stop==="budget"||r.stop==="limit")break;
  if(r.stop==="deficit")throw Error("unexpected unbounded deficit");
  const q=step(f,G);stats.calls++;cost+=q.cost;
  if(q.gates)addGates(gates,q.gates);else if(q.gate!==null)gates[q.gate]=(gates[q.gate]||0n)+1n;
  if(!q.G){halt=true;break}
  if(classify(q.G)!=="even")throw Error("expected even");
  G=q.G;n++;even++;
 }
 return {f,n,cost,G,gates,even,stats,halt};
}
function cleanRuns(xs){
 return join([[2,1n],[0,1n]],...xs.map((x,i)=>i===0?[[3,x]]:[[4,1n],[3,x]]),[[2,1n]]);
}
const p5=k=>5n**BigInt(k);
// Exact first-even event in the full-depth clean regime; null outside it.
function firstEvenClean(xs){
 if(!xs.length||xs.some(x=>typeof x!=="bigint"||x<0n))throw Error("bad clean vector");
 const k=xs.length-1;
 if(xs[k]<1n)return null;
 for(let i=0;i<k;i++)if(xs[i]<9n*p5(k-i-1))return null;
 const ys=[6n*p5(k)-3n];
 for(let i=0;i<k;i++)ys.push(xs[i]-9n*p5(k-i-1));
 ys.push(xs[k]);
 let c=37n,r=0n;
 for(let i=k;i>=0;i--){
  const n=i===0?0n:1n,m=xs[i];
  c+=r*(50n*n+10n*m+254n)+135n*r*(r-1n)+40n*n+210n*r+10n*m+171n+(i===0?0n:21n);
  r=5n*r+(i===0?3n:4n);
 }
 return {xs:ys,G:cleanRuns(ys),cost:c,n:r+1n};
}
// Given a halting suffix with r odd returns, apply a 4-prefix and its wrapper.
// Caller must establish the borrowing inequality m>=D; this routine counts only.
function haltLiftCost(c,r,m,n){
 return c+r*(50n*n+10n*m+254n)+135n*r*(r-1n)+34n*n+192n*r+4n*m+152n;
}
module.exports={leading3,shiftLead,oddPrefixBorrow,driveBorrow,cleanRuns,firstEvenClean,haltLiftCost};
