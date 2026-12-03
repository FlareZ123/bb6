"use strict";
const {join}=require("./nested-odd.js");
const {shiftLead,leading3,cleanRuns,firstEvenClean}=require("./borrowed-counters.js");
const {partialClean}=require("./post-clean.js");
const variants=["0RA","1RA","1LA","1LB","0RE","0RB","1LC","0LC","0LE"];
const p5=k=>5n**BigInt(k);
// With one unit of slack at x1, exact first even or first F0 query.
// With four units, exact first even including all intervening F0 returns.
// Smaller positive slack is accepted whenever the precise gate guard holds.
// All other inner counters obey the ordinary full-clean thresholds.
function outerCollision(f,xs,throughGate=false){
 const k=xs.length-1,m=xs[0];
 if(k<1||!variants.includes(f)||xs.some(x=>typeof x!=="bigint"||x<0n)||xs[k]<1n)return null;
 const p=p5(k-1),D1=9n*p,D2=k===1?1n:9n*p5(k-2);
 for(let i=1;i<k;i++)if(xs[i]<9n*p5(k-i-1))return null;
 if(m>=D1){let e=firstEvenClean(xs);return {kind:"even",G:e.G,n:e.n,cost:e.cost,b:"full",gates:{}}}
 if(xs[1]<D2+1n)return null;
 const r2=p-1n,part=t=>t===0n&&k===1?{G:[[2,1n]],cost:0n}:partialClean(xs,2,t);
 // Full final event of V2, using its initial 4 move and leading 3 transport.
 const all=k===1?{G:cleanRuns([1n]),cost:37n}:(()=>{let e=firstEvenClean(xs.slice(2));return {G:cleanRuns([e.xs[0]+1n,...e.xs.slice(1)]),cost:21n+e.cost+10n*e.n}})();
 const phase=t=>{let v=part(t),ell=leading3(v.G),r=r2-t;return {W:shiftLead(v.G,-ell),ell,r,cost:all.cost-v.cost-10n*ell*(r+1n),Q:shiftLead(all.G.slice(2),-ell),part:v}};
 let j=0n,b=Number(m%9n),q=m/9n;
 if(m>=2n)j=5n*q+BigInt([-1,0,1,1,2,2,3,3,4][b]);
 const u=partialClean(xs,1,j),n=6n*j;
 let R=5n*j,C=u.cost+j*(10n*m+254n)+135n*j*(j-1n),gates=0n;
 let a=j?(j-1n)/5n:0n,d=j?(j-1n)%5n:-1n;
 let t=a+(d===4n?1n:0n),h=phase(t),X=xs[1]-3n*a+h.ell-(d===4n?2n:d>0n?1n:0n);
 const add=(count,cost)=>{R+=count;C+=cost};
 const finish=(G,kind="even")=>({kind,G,n:R,cost:C,b:m<2n?"m"+m:b,j,X,gates:gates?{3:gates}:{}});
 const livePrefix=(steps,cost,H=n)=>add(BigInt(steps),BigInt(cost)+10n*H*BigInt(steps));
 const leadEvent=(H,extra=0n)=>{add(h.r+1n,h.cost+10n*H*(h.r+1n)+extra);return finish(join([[2,1n],[0,1n],[3,H]],h.Q))};
 const twoHundred=(N,Z)=>{let r=h.r;add(5n*r+1n,h.cost+r*(50n*N+10n*Z+324n)+135n*r*(r-1n)+10n*N+10n*Z+16n);return finish(join([[2,1n],[0,1n],[3,N+6n*r],[4,1n]],shiftLead(h.Q,Z-3n*r)))};
 function gate(H,Y,outer=false,extra=0n){
  const D=3n*h.r+1n-leading3(h.Q);
  if(Y<2n)return null;
  if(!outer){
   if((f==="1LA"||f==="0LE")&&(Y<4n||Y-2n<D))return null;
   if(f==="0RB"&&(Y<3n||Y-1n<D))return null;
   if(f==="1LC"&&(Y<4n||Y-3n<D))return null;
   if(f==="0LC"&&Y<4n)return null;
  }else if((f==="0RB"||f==="0LC")&&(Y<4n||Y-2n<D))return null;

  // H includes the two leading-3 equivalents of a 212 continuation.
  const c={ "0RA":27n,"1RA":27n,"1LA":21n,"1LB":31n,"0RE":29n,"0RB":19n,"1LC":35n,"0LC":49n,"0LE":41n }[f];
  let Q=null;
  if(f==="0RA")Q=join([[2,1n],[3,Y]],h.W);
  if(f==="1RA")Q=join([[2,1n],[0,1n],[2,1n],[3,Y-1n]],h.W);
  if(f==="0RE"||f==="1LB")Q=join([[3,1n],[2,1n],[3,Y-1n]],h.W);
  gates++;add(1n,c+10n*H+extra+(outer?(Q?16n:24n):0n));
  if(Q)return finish(join([[2,1n],[0,1n],[3,H]],outer?[[4,1n]]:[],Q));
  if(!outer){
   if(f==="1LA"||f==="0LE"){livePrefix(4,270,H);return twoHundred(H+6n,Y-3n)}
   if(f==="0RB"){livePrefix(4,226,H);return twoHundred(H+5n,Y-2n)}
   if(f==="1LC"){livePrefix(8,660,H);return twoHundred(H+10n,Y-4n)}
   if(f==="0LC"){livePrefix(3,215,H);return finish(join([[2,1n],[0,1n],[3,H+6n],[2,1n],[0,1n],[3,Y-4n]],h.W))}
  }else{
   if(f==="1LA"||f==="0LE")return gate(H+3n,Y-1n,false,4n);
   if(f==="0RB"){livePrefix(5,395,H);return twoHundred(H+8n,Y-3n)}
   if(f==="1LC"){livePrefix(2,114,H);return leadEvent(H+Y+4n)}
   if(f==="0LC"){livePrefix(5,389,H);return twoHundred(H+8n,Y-3n)}
  }
  throw Error("unknown gate");
 }
 if(m===0n){livePrefix(4,200);return twoHundred(n+4n,X)}
 if(m===1n){livePrefix(5,289);return leadEvent(n+7n+X)}
 switch(b){
 case 0:
  livePrefix(3,135);
  if(!h.r){add(1n,h.cost+10n*(n+3n+X)+32n);return finish(join([[2,1n],[0,1n],[3,n+3n],[4,2n],[3,X]],h.Q))}
  {let next=part(t+1n),Q=shiftLead(next.G,-h.ell);add(1n,next.cost-h.part.cost-10n*h.ell+10n*(n+3n+X)+48n);
   if(!throughGate)return finish(join([[3,n+4n],[2,1n],[1,1n],[2,1n],[1,1n],[3,X-1n]],Q),"gate");
   let Y=X-1n+leading3(Q);h=phase(t+1n);return gate(n+6n,Y,false,4n)}
 case 1:livePrefix(2,80);return throughGate?gate(n+2n,X,true):finish(join([[3,n+2n],[2,1n],[0,2n],[1,1n],[3,X]],h.W),"gate");
 case 2:livePrefix(7,489);return twoHundred(n+8n,X-2n);
 case 3:livePrefix(6,410);return finish(join([[2,1n],[0,1n],[3,n+8n],[2,1n],[0,1n],[3,X-2n]],h.W));
 case 4:livePrefix(3,139);return leadEvent(n+X+5n,4n);
 case 5:livePrefix(5,303);return throughGate?gate(n+7n,X):finish(join([[3,n+7n],[1,1n],[3,X]],h.W),"gate");
 case 6:livePrefix(4,220);return finish(join([[2,1n],[0,1n],[3,n+5n],[2,1n],[0,1n],[3,X-1n]],h.W));
 case 7:livePrefix(6,388);return leadEvent(n+8n+X);
 case 8:livePrefix(4,220);return finish(join([[2,1n],[0,1n],[3,n+4n],[2,1n],[0,1n],[2,1n],[3,X-1n]],h.W));
 }
}
module.exports={outerCollision,variants};
