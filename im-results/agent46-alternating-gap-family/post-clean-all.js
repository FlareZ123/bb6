"use strict";
const {cleanRuns}=require("./borrowed-counters.js");
const {partialClean,dirty,postClean}=require("./post-clean.js");
const variants=["0RA","1RA","1LA","1LB","0RE","0RB","1LC","0LC","0LE"];
function extendedPostClean(f,xs){
 const k=xs.length-1;
 if(k%2)return postClean(f,xs);
 if(k<2||!variants.includes(f))return null;
 const p=5n**BigInt(k-1),m=xs[0];
 if(m!==6n*p-3n||xs[k]<1n)return null;
 const extra=f==="0LC"?3n:f==="1LC"?2n:1n;
 for(let i=1;i<k;i++)if(xs[i]<9n*5n**BigInt(k-i-1)+(i===1?extra:0n))return null;
 const j=(10n*p-8n)/3n,n=6n*j,u=partialClean(xs,1,j);
 let C=u.cost+j*(10n*m+254n)+135n*j*(j-1n);
 const X=xs.slice(1).map((x,i)=>i===k-1?x-1n:x-6n*5n**BigInt(k-i-2)-(i===0?1n:0n));
 const T=X.map((_,i)=>i===0?0:i%2===1?1:0),N=n+7n,XX=X[0]+2n;
 const gate={"0RA":91n,"1RA":91n,"1LA":85n,"1LB":95n,"0RE":93n,"0RB":83n,"1LC":99n,"0LC":113n,"0LE":105n}[f];
 C+=50n*n+10n*XX+248n+gate;
 let count=5n*j+5n,even=0,ys;
 const change=v=>X.map((x,i)=>x+(i===0?v:0n));
 function finish(d,H,surcharge,cnt){ys=[H+d.ys[0],...d.ys.slice(1)];C+=surcharge+d.C+d.e+10n*H*(d.r+1n);count+=cnt+d.r+1n;}
 if(["0RE","1LB","0RA"].includes(f)){
  const M=N-(f==="0RA"?1n:0n),d=dirty(T,change(f==="0RA"?1n:0n));
  ys=[M+44n+d.ys[0],...d.ys.slice(1)];
  C+=20n*M+13053n+d.C+d.e+10n*(M+44n)*d.r;count+=15n+41n+d.r;even=4;
 }else if(f==="1LA"||f==="0LE"){finish(dirty(T,X),N+2n,10n*N+35n,1n);even=1;}
 else if(f==="0RB"){finish(dirty(T,change(1n)),N+1n,10n*N+21n,1n);even=1;}
 else if(f==="1LC"){finish(dirty(T,change(-1n)),N+6n,50n*N+265n,5n);even=1;}
 else if(f==="0LC"){
  const d=dirty([0,...T],[N+5n,...change(-2n)]);
  ys=d.ys;C+=30n*N+185n+d.C+d.e;count+=3n+d.r+1n;even=2;
 }else if(f==="1RA"){
  const d=dirty(T.slice(1),X.slice(1)),x=X[0]+1n,r=d.r,M=N-1n;
  // A2 = one countdown, then leading-3 shift of A1.
  const C1=d.C+r*(10n*x+344n)+135n*r*(r-1n)+35n,e1=d.e+30n*r+10n*x+26n,r1=5n*r+1n;
  const C2=C1+35n+10n*r1,e2=e1+10n,r2=r1+1n,ell2=6n*r+2n;
  const C3=C2+r2*(10n*M+434n)+135n*r2*(r2-1n)+135n,e3=e2+30n*r2+10n*M+36n,r3=5n*r2+3n;
  ys=[6n*r2+3n,M-3n*r2-1n+ell2,x-3n*r+d.ys[0],...d.ys.slice(1)];
  C+=C3+e3;count+=r3+1n;even=2;
 }
 return {G:cleanRuns(ys),xs:ys,cost:C,n:count,even,gates:{3:1n}};
}
module.exports={extendedPostClean};
