"use strict";
const {join}=require("./nested-odd.js");
const {shiftLead,cleanRuns}=require("./borrowed-counters.js");
const p5=k=>5n**BigInt(k);
const V=(xs,i)=>join(...xs.slice(i).map(x=>[[4,1n],[3,x]]),[[2,1n]]);
// Valid under the full-depth inner budgets, with 0<=t<5^(k-i+1).
function partialClean(xs,i,t,memo=new Map){
 const key=i+":"+t;if(memo.has(key))return memo.get(key);
 let z;
 if(!t)z={G:V(xs,i),cost:0n};
 else{
  const a=(t-1n)/5n,d=(t-1n)%5n,m=xs[i],n=1n+6n*a;
  const u=partialClean(xs,i+1,a,memo);
  let G=shiftLead(u.G,m-3n*a),cost=21n+u.cost+a*(304n+10n*m)+135n*a*(a-1n);
  if(d<=3n){
   if(d){if(G[0][0]!==3)throw Error("countdown");G=join([[Number(3n-d),1n],[3,G[0][1]-1n]],G.slice(1));}
   z={G:join([[3,n+d],[2,1n],[0,1n]],G),cost:cost+d*(10n*n+35n)+5n*d*(d-1n)};
  }else{
   const v=partialClean(xs,i+1,a+1n,memo);
   z={G:join([[3,n+4n],[2,1n],[1,1n]],shiftLead(v.G,m-3n*a-2n)),cost:cost+30n*n+135n+v.cost-u.cost+10n*n+10n*(m-3n*a)+44n};
  }
 }
 memo.set(key,z);return z;
}
// Dirty nested wrappers 20 3^X (type 0), 201 3^X (type 1).
// The endpoint is clean; all odd returns precede one even return.
function dirty(types,X){
 let r=0n,C=0n,e=37n,ell=0n,ys=[1n];
 for(let i=X.length-1;i>=0;i--){
  const x=X[i],a=BigInt(types[i]),D=3n*r+1n-ell;
  if((a!==0n&&a!==1n)||x<D-a)throw Error("dirty budget "+i);
  C+=r*(10n*x+434n-90n*a)+135n*r*(r-1n)+135n-100n*a;
  e+=30n*r+10n*x+36n-10n*a;
  ell=6n*r+3n-2n*a;
  ys=[ell,x-3n*r-1n+a+ys[0],...ys.slice(1)];
  r=5n*r+3n-2n*a;
 }
 return {r,C,e,ell,ys};
}
function postClean(f,xs){
 const k=xs.length-1;if(k<2)return null;
 const p=p5(k-1),odd=k%2===1,m=xs[0];
 if(m!==6n*p-3n||(!odd&&!["0RE","1LB"].includes(f))||xs[k]<1n)return null;
 for(let i=1;i<k;i++)if(xs[i]<9n*p5(k-i-1)+(i===1?(odd?2n:1n):0n))return null;
 const j=(10n*p-(odd?7n:8n))/3n,n=6n*j,u=partialClean(xs,1,j);
 const C=u.cost+j*(10n*m+254n)+135n*j*(j-1n);
 const X=xs.slice(1).map((x,i)=>i===k-1?x-1n:x-6n*p5(k-i-2)-(i===0?1n:0n));
 if(odd){
  const d=dirty([0,...X.map((_,i)=>i===0?0:(i+1)%2)], [n+8n,...X]);
  return {xs:d.ys,G:cleanRuns(d.ys),n:5n*j+6n+d.r+1n,cost:C+410n+60n*n+d.C+d.e,even:2,gates:{}};
 }
 const N=n+7n,XX=X[0]+2n,d=dirty(X.map((_,i)=>i===0?0:i%2===1?1:0),X);
 const ys=[N+44n+d.ys[0],...d.ys.slice(1)];
 return {xs:ys,G:cleanRuns(ys),n:5n*j+5n+15n+41n+d.r,cost:C+50n*n+10n*XX+341n+(f==="1LB"?2n:0n)+10n*N+1283n+10n*N+11770n+d.C+d.e+10n*(N+44n)*d.r,even:4,gates:{3:1n}};
}
module.exports={partialClean,dirty,postClean};
