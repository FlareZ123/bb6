"use strict";
// Mixed dirty-tag signed clocks and an arbitrary outer-counter first phase.
// All arithmetic is exact BigInt. See MixedDirtyClock.md for the proof.
const {join,classify}=require("./nested-odd.js");
const {leading3,shiftLead}=require("./borrowed-counters.js");
const variants=["0RA","1RA","0RE","1LB","0RB","1LA","0LC","1LC","0LE"];
const tags=["4","20","202","201","200","21"];
const offset={"4":0n,"20":0n,"202":-1n,"201":-1n,"200":-1n,"21":1n};
const countdown=["20","202","201","200"];
const lit=s=>[...s].map(x=>[Number(x),1n]);
const word=(tag,x,W)=>join(lit(tag),[[3,x]],W);
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const eq=(a,b)=>ser(a)===ser(b);
const base={
 depth:0,r:0n,ell:0n,D:1n,C:0n,e:37n,Q:[[3,1n],[2,1n]],G:[[2,1n]],
 leadingAt(t){if(t!==0n)throw Error("base time");return 0n},
 part(t){if(t!==0n)throw Error("base time");return {G:this.G,ell:0n,cost:0n,tag:null}}
};
function make(tag,X,child=base){
 if(!tags.includes(tag)||typeof X!=="bigint"||X<0n)throw Error("invalid tag/count");
 const slack=X-child.D-offset[tag];if(slack<0n)throw Error("unfunded "+tag);
 const d0=BigInt(Math.max(0,countdown.indexOf(tag)));
 const pre=tag==="4"||tag==="21",H=tag==="4"?1n:tag==="21"?2n:0n;
 const c0=tag==="4"?21n:tag==="21"?35n:0n;
 const m=X-offset[tag],r0=5n*child.r+3n,ell0=6n*child.r+3n;
 const CV=child.C+child.r*(10n*m+434n)+135n*child.r*(child.r-1n)+135n;
 const EV=child.e+30n*child.r+10n*m+36n;
 const r=r0-d0+BigInt(pre),ell=ell0-d0+H,D=3n*r+1n-ell;
 const C=pre?c0+CV+10n*H*r0:CV-(35n*d0+5n*d0*(d0-1n))-10n*d0*r;
 const e=EV+10n*(H-d0);
 const Q=join([[3,ell],[4,1n]],shiftLead(child.Q,m-3n*child.r-1n));
 const G=word(tag,X,child.G),cache=new Map();
 function leadingAt(j){
  if(j<0n||j>r)throw Error("phase time");
  if(pre&&j===0n)return 0n;
  const t=j+d0-BigInt(pre);return 6n*(t/5n)+t%5n+H-d0;
 }
 function part(j){
  if(j<0n||j>r)throw Error("phase time");
  if(cache.has(j))return cache.get(j);
  let z;
  if(pre&&j===0n)z={G,ell:0n,cost:0n,tag,x:X,child,childTime:0n,slack};
  else{
   const t=j+d0-BigInt(pre),a=t/5n,d=t%5n,k=a+BigInt(d===4n);
   const p=child.part(k);
   const tail=shiftLead(p.G,-p.ell);
   const x=m-3n*a+p.ell-(d===4n?2n:d>0n?1n:0n);
   const lead=6n*a+d+H-d0;
   const tc=d===4n?210n*a+10n*m+179n:d*(60n*a+35n)+5n*d*(d-1n);
   const virt=p.cost+a*(10n*m+254n)+135n*a*(a-1n)+tc;
   const cost=pre?c0+virt+10n*H*t:virt-(35n*d0+5n*d0*(d0-1n))-10n*d0*j;
   const tg=d===4n?"21":countdown[Number(d)];
   z={G:join([[3,lead]],word(tg,x,tail)),ell:lead,cost,tag:tg,x,child,childTime:k,slack};
   const Dleft=3n*(child.r-k)+1n-(child.ell-p.ell);
   if(x!==Dleft+offset[tg]+slack)throw Error("phase credit identity");
  }
  cache.set(j,z);return z;
 }
 return {tag,X,child,slack,depth:child.depth+1,r,ell,D,C,e,Q,G,part,leadingAt};
}
function stack(types,counts){
 if(types.length!==counts.length)throw Error("stack shape");let u=base;
 for(let i=types.length-1;i>=0;i--)u=make(types[i],counts[i],u);return u;
}
function withSlacks(types,slacks){
 if(types.length!==slacks.length)throw Error("stack shape");let u=base;
 for(let i=types.length-1;i>=0;i--)u=make(types[i],u.D+offset[types[i]]+slacks[i],u);return u;
}
function remain(u,t=0n){
 const p=u.part(t),r=u.r-t,ell=u.ell-p.ell;
 return {u,t,W:shiftLead(p.G,-p.ell),Q:shiftLead(u.Q,-p.ell),r,D:3n*r+1n-ell,ell0:p.ell,
 cost:u.C+u.e-p.cost-10n*p.ell*(r+1n),p};
}
function maxCredit(h,m){
 if(m===0n)return 0n;
 let a=0n,b=h.r+1n;
 while(b-a>1n){
  const j=(a+b)/2n,D=3n*j+1n-(h.u.leadingAt(h.t+j)-h.ell0);
  if(D<=m+1n)a=j;else b=j;
 }
 return a;
}
function collisionInfo(m,V){
 if(typeof m!=="bigint"||m<0n||V.depth<2)throw Error("outer domain");
 if(m>=V.D)return {kind:"full"};
 const j=maxCredit(remain(V),m),p=V.part(j),L=m+1n-(3n*j+1n-p.ell);
 const h=remain(p.child,p.childTime),s=p.x-h.D-offset[p.tag];
 if((L!==0n&&L!==1n)||s<0n||(p.tag==="21"&&L!==0n)||(p.tag==="200"&&L===1n&&h.r===0n))
  throw Error("collision guard");
 const row=p.tag==="4"?(L?"4/1":"4/0"):p.tag==="20"?(L?"b3":"b2"):
 p.tag==="202"?(L?"b5":"b4"):p.tag==="201"?(L?"b7":"b6"):
 p.tag==="200"?(L?"b0":"b8"):"b1";
 return {kind:"collision",row,j,L,p,h,s};
}
function verdict(f,m,V){
 if(!variants.includes(f))throw Error("variant");const z=collisionInfo(m,V);
 if(z.kind==="full")return "even";
 const {row,s,h}=z;
 if(f==="0LC")return (row==="b0"&&h.r===1n&&s===0n)||
 (row==="b5"&&((h.r===0n&&(s===0n||s===2n))||(h.r===1n&&s===0n)))?"halt":"even";
 if(f==="1LC")return row==="b5"&&s===0n&&(h.r===0n||(h.u.depth>=2&&h.p.slack===0n))?"halt":"even";
 return "even";
}
function firstEvent(f,m,V,step,record=false,{opaque=false}={}){
 const T=record?require("./credit-trace.js"):null,pieces=[];
 const info=collisionInfo(m,V),pred=opaque?null:verdict(f,m,V);
 if(info.kind==="full"){
  const u=make("20",m,V);return {kind:"even",G:join(lit("20"),u.Q),n:u.r+1n,cost:u.C+u.e,gates:{},direct:0,peak:u.D,lastLeading:u.ell,terminalCost:u.e,...(record?{trace:T.funded(u)}:{})};
 }
 const {j,L,p,h:initial}=info,n0=6n*j,X=p.x;
 let h=initial,G=join([[3,n0]],lit("20"),[[3,L]],shiftLead(p.G,-p.ell));
 let n=5n*j,cost=p.cost+j*(10n*m+254n)+135n*j*(j-1n),gates={},direct=0,kind=null,peak=9n*j+1n,lastLeading=n0,terminalCost=null,exposure=null;
 // n counts only odd returns until the terminal event. Skipped segments
 // have monotone deficit, except their initial lead jump (whose entry is retained).
 if(record)pieces.push(T.wrap(T.funded(V),m,0n,5n*j));
 function oddEnd(lead){lastLeading=lead;const d=3n*n+1n-lead;if(d>peak)peak=d}
 const result=()=>{
  if(pred!==null&&kind!==pred)throw Error("verdict discrepancy "+ser({f,m,row:info.row,s:info.s,r:initial.r,kind,pred,G}));
  if(kind!=="expose"&&terminalCost===null)throw Error("missing terminal cost");
  return {kind,G,n,cost,gates,direct,row:info.row,peak,lastLeading,terminalCost,...(exposure?{exposure}:{}),...(record?{trace:T.concat(pieces)}:{})};
 };
 function one(){
  const old=G,q=step(f,G);direct++;
  if(q.kind==="expose"){if(!opaque)throw Error("unexpected opaque exposure");kind="expose";exposure=q;return false}
  cost+=BigInt(q.cost);
  if(q.gates)for(const [k,v] of Object.entries(q.gates))gates[k]=(gates[k]??0n)+BigInt(v);
  else if(q.gate!==null&&q.gate!==undefined)gates[q.gate]=(gates[q.gate]??0n)+1n;
  G=q.G;if(!G){kind="halt";terminalCost=BigInt(q.cost);return false}n++;
  if(classify(G)==="even"){kind="even";terminalCost=BigInt(q.cost);return false}if(record)pieces.push(T.one(old,q));oddEnd(leading3(G));return true;
 }
 function moves(k){for(let i=0;i<k;i++)if(!one())return false;return true}
 function terminal(){
  for(let i=0;i<80;i++)if(!one())return result();
  throw Error("terminal certificate horizon "+ser({f,m,row:info.row,s:info.s,r:h.r,G}));
 }
 function finishLead(H,extra=0n,expected=null){
  if(!eq(G,expected??join([[3,H]],h.W)))throw Error("lead seam "+ser({f,G,H,W:h.W}));
  if(record&&h.r>0n){
   const start=G,part=T.shift(T.slice(T.funded(h.u),h.t),H-h.ell0);
   pieces.push(T.endpointTrace(h.r,t=>{if(t===0n)return {G:start,cost:0n,gates:{}};const q=part.at(t);return {...q,cost:q.cost+extra}}));
  }
  n+=h.r;if(h.r>0n)oddEnd(H+h.u.ell-h.ell0);n++;
  terminalCost=h.u.e-10n*h.ell0+10n*H+(h.r===0n?extra:0n);
  cost+=h.cost+10n*H*(h.r+1n)+extra;
  G=join(lit("20"),[[3,H]],h.Q);kind="even";return result();
 }
 function finish200(N,Z){
  if(N<3n||Z<0n||!eq(G,join([[3,N]],word("200",Z,h.W))))throw Error("200 seam "+ser({f,N,Z,G,W:h.W}));
  const M=Z+1n,r=h.r;
  if(M>=h.D){
   if(record&&r>0n){const child=T.shift(T.slice(T.funded(h.u),h.t),-h.ell0);pieces.push(T.slice(T.wrap(child,M,N-3n,5n*r+3n),3n));}
   n+=5n*r;if(r>0n)oddEnd(N+6n*r);n++;
   terminalCost=h.u.e-10n*h.ell0+30n*r+10n*N+10n*Z+16n;
   cost+=h.cost+r*(50n*N+10n*Z+324n)+135n*r*(r-1n)+10n*N+10n*Z+16n;
   G=join(lit("20"),[[3,N+6n*r],[4,1n]],shiftLead(h.Q,Z-3n*r));kind="even";return result();
  }
  const k=maxCredit(h,M),H=N-3n;
  if(k>0n){
   const z=remain(h.u,h.t+k),ell=z.ell0-h.ell0;
   const cp=z.p.cost-h.p.cost-10n*h.ell0*k;
   if(record){const child=T.shift(T.slice(T.funded(h.u),h.t),-h.ell0);pieces.push(T.slice(T.wrap(child,M,H,5n*k),3n));}
   n+=5n*k-3n;oddEnd(H+6n*k);cost+=cp+k*(50n*H+10n*M+254n)+135n*k*(k-1n)-(30n*H+135n);
   G=join([[3,H+6n*k]],lit("20"),[[3,M-3n*k+ell]],z.W);h=z;
  }
  return terminal();
 }
 function gate(H,Y,enclosed=false){
  if(Y<2n)return terminal();
  if(!one())return result();
  if(!enclosed){
   if(f==="1LA"||f==="0LE"){if(Y<4n)return terminal();if(!moves(4))return result();return finish200(H+6n,Y-3n)}
   if(f==="0RB"){if(Y<3n)return terminal();if(!moves(4))return result();return finish200(H+5n,Y-2n)}
   if(f==="1LC"){if(Y<4n)return terminal();if(!moves(8))return result();return finish200(H+10n,Y-4n)}
   if(f==="0LC"){if(Y<4n)return terminal();return terminal()}
  }else{
   if(f==="1LA"||f==="0LE")return gate(H+3n,Y-1n);
   if(f==="0RB"||f==="0LC"){if(Y<4n)return terminal();if(!moves(5))return result();return finish200(H+8n,Y-3n)}
   if(f==="1LC"){if(!moves(2))return result();return finishLead(H+Y+4n)}
  }
  throw Error("unexpected odd gate output "+f);
 }
 switch(info.row){
  case "4/0":if(!moves(4))return result();return finish200(n0+4n,X);
  case "4/1":if(!moves(5))return result();return finishLead(n0+7n+X);
  case "b0":{
   if(!moves(4))return result();
   const z=remain(h.u,h.t+1n),Y=X-1n+z.ell0-h.ell0;h=z;
   return gate(n0+6n,Y);
  }
  case "b1":if(!moves(2))return result();return gate(n0+2n,X,true);
  case "b2":if(X<2n)return terminal();if(!moves(7))return result();return finish200(n0+8n,X-2n);
  case "b3":return terminal();
  case "b4":if(X===0n)return terminal();if(!moves(3))return result();
   return finishLead(n0+X+5n,4n,join([[3,n0+3n]],lit("212"),[[3,X]],h.W));
  case "b5":if(!moves(5))return result();return gate(n0+7n,X);
  case "b6":return terminal();
  case "b7":if(X===0n)return terminal();if(!moves(6))return result();return finishLead(n0+8n+X);
  case "b8":return terminal();
  default:throw Error("unknown row");
 }
}
module.exports={variants,tags,offset,base,make,stack,withSlacks,remain,maxCredit,collisionInfo,verdict,firstEvent,lit,word,ser,eq};
