"use strict";
const core = require("./periodic-spectrum.cjs");
const floor = (a,b) => a>=0n?a/b:-((-a+b-1n)/b);
const assert = (b,m) => {if(!b)throw Error(m)};
function wideFactory(M){
 const F=core.factory(M);
 function seek(w,L,B,H,allowPrevious=false){
  const t=F.seek(w,L,B,H);
  if(H>=t.high-2n)return {possible:true,visits:t.visits,phase:t.j};
  if(H-1n===B&&!allowPrevious)return {possible:false,visits:t.visits};
  const u=F.seek(w,L,B,H-1n===B?B+w.mass:H-1n);
  const end=H-1n===B?u.high-w.mass:u.high;
  return {possible:u.p===1n&&end+1n===H,visits:t.visits+u.visits,phase:u.j};
 }
 function exclude(w,B,{highOnly=false,maxProbes=1000000}={}){
  assert(w.n>0n,"nonempty");
  const L=F.fixed(w),S=w.mass;let g=1n,t=S,a=0,b=0;
  while(t%2n===0n){t/=2n;g*=2n;a++}
  while(t%5n===0n){t/=5n;b++}
  assert(t===1n,"period factor");
  let probes=0,visits=0;
  function hit(H,previous,kind,e){
   assert(++probes<=maxProbes,"probe cap");
   const t=seek(w,L,B,H,previous);visits+=t.visits;
   return t.possible?{H,kind,e,...t}:null;
  }
  if(!highOnly)for(let e=0,P=1n;e<a;e++,P*=2n){
   if(P<=B)continue;
   const n=floor(P-B-1n,S),H=P-n*S;
   const z=hit(H,n>0n,"small",e);
   if(z)return {excluded:false,probes,visits,witness:z};
  }
  for(let H=(floor(B,g)+1n)*g;H<=B+S;H+=g){
   if(b&&H/g%5n===0n)continue;
   const z=hit(H,true,"high",null);
   if(z)return {excluded:false,probes,visits,witness:z};
  }
  return {excluded:true,probes,visits,L,S};
 }
 return {...F,wideSeek:seek,wideExclude:exclude};
}
function check(){
 let seed=0x5ca7a17b;
 function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 function direct(ss,L,B){
  let a=[];
  for(const s of ss){const p=(L+s)%2n,l=(L+s+1n)/2n+2n;B+=s+6n+L-l;L=l;a.push({low:B-2n,high:B+p});}
  return {L,B,a};
 }
 function member(xs,H){return xs.some(x=>x.low<=H&&H<=x.high)}
 let seekChecks=0,periodChecks=0,positive=0,negative=0,transientChecks=0;
 for(let i=0;i<2000;i++){
  const k=1+rnd(12),ss=Array.from({length:k},()=>BigInt(rnd(30))),M=40n,F=wideFactory(M),w=F.word(ss);
  const L=F.fixed(w),B=BigInt(rnd(100)),d=direct(ss,L,B);assert(d.L===L&&d.B===B+w.mass,"period mass");
  for(let H=B+1n;H<=d.B;H++)for(const p of [false,true]){
   const yes=member(d.a,H)||(p&&member(d.a,H+w.mass));
   assert(F.wideSeek(w,L,B,H,p).possible===yes,"wide seek");seekChecks++;
  }
  let x=BigInt(rnd(1000)),l=L,q=B+L,H=10;
  for(let j=0;j<H+5*k;j++){
   const s=ss[j%k],p=(l+s)%2n;
   l=(l+s+1n)/2n+2n;
   const odd=(x+s)%2n===1n;x=odd?(x+s+9n)/2n:(x+s)/2n+2n;q+=s+6n;
   if(j+1>=H)assert(l<=x+1n&&x<=l+5n,"logarithmic envelope");
   if(j>=H){
    if(!odd){const gate=q-x;assert(q-l-2n<=gate&&gate<=q-l+p,"transient guard");}
    transientChecks++;
   }
  }
 }
 for(let i=0;i<4000;i++){
  const a=3+rnd(6),b=rnd(3),S=(1n<<BigInt(a))*5n**BigInt(b),k=1+rnd(Math.min(25,Number(S/6n)));let rem=S-6n*BigInt(k),ss=[];
  for(let j=0;j<k;j++){const v=j+1===k?rem:BigInt(rnd(Number(rem+1n)));ss.push(v);rem-=v}
  const M=ss.reduce((a,b)=>a>b?a:b,0n)+4n,F=wideFactory(M),w=F.word(ss),L=F.fixed(w),B=BigInt(rnd(Number(2n*S+1n))),d=direct(ss,L,B);
  let actual=false;const ord=b===0?1:4*5**(b-1);
  for(let e=0,P=1n;e<a+ord+30;e++,P*=2n){
   if(P<=B)continue;
   const n=floor(P-B-1n,S),H=P-n*S;
   if(member(d.a,H)||(n>0n&&member(d.a,H+S))){actual=true;break;}
  }
  const r=F.wideExclude(w,B);assert(r.excluded===!actual,"wide period classification");
  periodChecks++;if(actual)positive++;else negative++;
 }
 const F=wideFactory(30n),first=F.wideExclude(F.word([2n]),11n),second=F.wideExclude(F.word([3n,17n]),8n);
 assert(first.excluded&&second.excluded,"early transient-robust lifts");
 const hugeF=wideFactory(100n);let huge=hugeF.leaf(2n);for(let i=0;i<4096;i++)huge=hugeF.cat(huge,huge);
 const large=hugeF.wideExclude(huge,huge.mass+3n);
 assert(large.excluded&&large.probes===1,"giant compressed guard");
 return {seekChecks,periodChecks,positive,negative,transientChecks,first,second,hugeCarriesBits:huge.n.toString(2).length,hugeProbes:large.probes,hugeVisits:large.visits};
}
module.exports={wideFactory,check};
if(require.main===module)console.log(JSON.stringify(check(),(_,v)=>typeof v==="bigint"?v.toString():v,2));
