"use strict";
const {join}=require("./nested-odd.js");
const {leading3}=require("./borrowed-counters.js");
const {partialClean}=require("./post-clean.js");
const p5=k=>5n**BigInt(k);
// The terminal tail of V_i: strip its leading 3 at its last odd phase.
function terminalTail(xs,i){
 const k=xs.length-1;
 return join(...xs.slice(i).map((x,j)=>[[2,1n],[0,2n],[3,x-(i+j===k?1n:9n*p5(k-i-j-1))]]),[[2,1n]]);
}
function minimumSlackHalt(f,xs){
 const k=xs.length-1;
 if(k<2||!["0LC","1LC"].includes(f)||xs.some(x=>typeof x!=="bigint"||x<0n)||xs[k]<1n)return null;
 const p=p5(k-1),m=xs[0],D2=9n*p5(k-2),s=xs[1]-D2;
 for(let i=1;i<k;i++)if(xs[i]<9n*p5(k-i-1))return null;
 let b=Number(m%9n),q=m/9n;
 if(m>=9n*p)return null;
 const direct=b===5&&q===p-1n&&s===0n;
 const family1=f==="1LC"&&k>=3&&b===5&&s===0n&&q<p-1n&&xs[2]===9n*p5(k-3);
 const family0=f==="0LC"&&((b===5&&q===p-2n&&s===0n)||(b===0&&q===p-1n&&s===0n)||(b===5&&q===p-1n&&s===2n));
 if(!direct&&!family1&&!family0)return null;
 const j=5n*q+BigInt(b===0?-1:2),n=6n*j,u=partialClean(xs,1,j),r=p-1n-(b===0?q-1n:q);
 let N=5n*j,C=u.cost+j*(10n*m+254n)+135n*j*(j-1n),gates={},L=0n,G;
 const add=(a,c)=>{N+=a;C+=c};
 const finish=(l,word,query)=>{L=l;G=join([[3,L]],word);C+=query;return {f,xs,N,C,G,L,gates,halt:true}};
 if(b===5)add(5n,303n+50n*n);
 if(direct){gates[2]=1n;L=n+7n;return finish(L,join([[1,1n]],terminalTail(xs,2)),4n*L+6n)}
 if(family1){
  const H=n+7n;gates={3:1n,2:1n};add(1n,35n+10n*H);
  if(r===1n)add(5n,319n+50n*H);
  else if(r===2n)add(10n,968n+100n*H);
  else{
   add(8n,660n+80n*H);
   const v=partialClean(xs,2,q),w=partialClean(xs,2,p-3n),ell=leading3(v.G),ellF=leading3(partialClean(xs,2,p-1n).G);
   const D=3n*r+1n-(ellF-ell),M=D-4n,h=H+7n,j2=r-2n;
   const child=w.cost-v.cost-10n*ell*j2;
   add(5n*j2-3n,child+j2*(50n*h+10n*M+254n)+135n*j2*(j2-1n)-30n*h-135n);
   const lead=h+6n*j2;add(5n,303n+50n*lead);
  }
  L=n+6n*r+9n;return finish(L,join([[1,1n]],terminalTail(xs,3)),4n*L+6n);
 }
 // 0LC direct t=3 gate followed by the two-return terminal prefix.
 let H=n+7n,extra=0n,tag=(r===1n?1:0);
 if(b===0){
  const t=q-1n,v=partialClean(xs,2,t),w=partialClean(xs,2,t+1n),ell=leading3(v.G);
  const D=3n*r+1n-(leading3(w.G)-ell),X=D-1n;
  add(3n,135n+30n*n);
  add(1n,w.cost-v.cost-10n*ell+10n*(n+3n+X)+48n);
  H=n+6n;extra=4n;tag=0;
 }
 gates={3:1n};add(1n,49n+10n*H+extra);
 add(2n,128n+20n*H);L=H+5n;
 const s2=xs[2]-(k===2?1n:9n*p5(k-3));
 return finish(L,join([[1,1n],[0,1n]],[[tag,1n]],[[3,s2]],terminalTail(xs,3)),4n*L+3n);
}
module.exports={minimumSlackHalt,terminalTail};
