"use strict";
// G16 exact robust periodic gate-spectrum query; all arithmetic is BigInt.
function G16Spectrum(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const min=(a,b)=>a<b?a:b;
 const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
 function factory(M){
  const evaluate=(r,x)=>{assert(x>=0n&&x<=M,"range");return r.base+(r.count===0n||x<r.first?0n:min(r.count,1n+(x-r.first)/r.stride))};
  const threshold=(r,y)=>{assert(r.base<y&&y<=r.base+r.count,"threshold range");return r.first+(y-r.base-1n)*r.stride};
  function record(base,count,first,stride){return {base,count,first:count===0n?0n:first,stride:count<=1n?1n:stride}}
  function leaf(s){assert(s>=0n&&s+4n<=M,"leaf cap");const g=x=>(x+s+1n)/2n+2n,base=g(0n),count=g(M)-base;return {n:1n,mass:s+6n,s,r:record(base,count,g(1n)>base?1n:2n,2n)}}
  const empty={n:0n,mass:0n,r:record(0n,M,1n,1n)};
  function cat(a,b){if(a.n===0n)return b;if(b.n===0n)return a;const base=evaluate(b.r,a.r.base),count=evaluate(b.r,a.r.base+a.r.count)-base;const first=count?threshold(a.r,threshold(b.r,base+1n)):0n;return {n:a.n+b.n,mass:a.mass+b.mass,left:a,right:b,r:record(base,count,first,a.r.stride*b.r.stride)}}
  function word(ss){let a=ss.map(leaf);if(!a.length)return empty;while(a.length>1){let b=[];for(let i=0;i<a.length;i+=2)b.push(i+1<a.length?cat(a[i],a[i+1]):a[i]);a=b}return a[0]}
  function fixed(w){let lo=0n,hi=M;while(lo<hi){let x=(lo+hi)/2n;if(evaluate(w.r,x)<=x)hi=x;else lo=x+1n}assert(evaluate(w.r,lo)===lo,"fixed");return lo}
  function seek(w,L,B,H){assert(w.n>0n&&B<H&&H<=B+w.mass+L-evaluate(w.r,L),"target range");let j=0n,visits=1;while(w.left){const a=w.left,l=evaluate(a.r,L),b=B+a.mass+L-l;if(H<=b)w=a;else{j+=a.n;L=l;B=b;w=w.right}visits++}const p=(L+w.s)%2n,l=evaluate(w.r,L),b=B+w.mass+L-l,low=b-(2n-p);return {possible:H>=low,j,low,high:b,postMin:l,p,visits}}
  function factor(S){let x=S,a=0,b=0,g=1n;while(x%2n===0n){x/=2n;a++;g*=2n}while(x%5n===0n){x/=5n;b++}assert(x===1n,"period factor");return {a,b,g}}
  function exclude(w,B,{highOnly=false,maxProbes=1000000}={}){
   assert(w.n>0n,"nonempty");const L=fixed(w),S=w.mass,{a,b,g}=factor(S);let probes=0,visits=0;
   const hit=(H,kind,e)=>{assert(++probes<=maxProbes,"probe cap");const t=seek(w,L,B,H);visits+=t.visits;return t.possible?{kind,e,H,...t}:null};
   if(!highOnly){for(let e=0,P=1n;e<a;e++,P*=2n){if(P<=B)continue;const H=P-floor(P-B-1n,S)*S;const x=hit(H,"small",e);if(x)return {excluded:false,probes,visits,witness:x}}}
   for(let H=(floor(B,g)+1n)*g;H<=B+S;H+=g){if(b&&H/g%5n===0n)continue;const x=hit(H,"high",null);if(x)return {excluded:false,probes,visits,witness:x}}
   return {excluded:true,probes,visits,L,S}
  }
  return {evaluate,leaf,cat,word,fixed,seek,exclude}
 }
 function check(){
  let seed=0x2a71333f;
  function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
  function direct(ss,L,B){let a=[];for(const s of ss){const p=(L+s)%2n,l=(L+s+1n)/2n+2n;B+=s+6n+L-l;L=l;a.push({low:B-2n+p,high:B})}return {L,B,a}}
  function member(a,H){return a.some(x=>x.low<=H&&H<=x.high)}
  let mapChecks=0,seekChecks=0,periodChecks=0,positive=0,negative=0;
  for(let i=0;i<2000;i++){
   const k=1+rnd(12),ss=Array.from({length:k},()=>BigInt(rnd(30))),M=40n,F=factory(M),w=F.word(ss);
   for(let L=0n;L<=M;L++){assert(F.evaluate(w.r,L)===direct(ss,L,0n).L,"bounded map");mapChecks++}
   const L=F.fixed(w),B=BigInt(rnd(100)),d=direct(ss,L,B);assert(d.L===L&&d.B===B+w.mass,"period mass");
   for(let H=B+1n;H<=d.B;H++){assert(F.seek(w,L,B,H).possible===member(d.a,H),"interval seek");seekChecks++}
  }
  for(let i=0;i<3000;i++){
   const a=3+rnd(6),b=rnd(3),S=(1n<<BigInt(a))*5n**BigInt(b),k=1+rnd(Math.min(25,Number(S/6n)));let rem=S-6n*BigInt(k),ss=[];
   for(let j=0;j<k;j++){const v=j+1===k?rem:BigInt(rnd(Number(rem+1n)));ss.push(v);rem-=v}
   const M=ss.reduce((a,b)=>a>b?a:b,0n)+4n,F=factory(M),w=F.word(ss),L=F.fixed(w),B=BigInt(rnd(Number(2n*S+1n))),d=direct(ss,L,B);
   let actual=false;const ord=b===0?1:4*5**(b-1);
   for(let e=0,P=1n;e<a+ord+20;e++,P*=2n){if(P<=B)continue;const H=P-floor(P-B-1n,S)*S;if(member(d.a,H)){actual=true;break}}
   const result=F.exclude(w,B);assert(result.excluded===!actual,"period classification");periodChecks++;if(actual)positive++;else negative++;
  }
  const F=factory(30n),first=F.exclude(F.word([2n]),11n),second=F.exclude(F.word([3n,17n]),8n);
  assert(first.excluded&&second.excluded,"first two robust lifts");
  const hugeF=factory(100n);let huge=hugeF.leaf(2n);for(let i=0;i<4096;i++)huge=hugeF.cat(huge,huge);
  const large=hugeF.exclude(huge,huge.mass+3n);assert(large.excluded&&large.probes===1,"huge compressed exclusion");
  return {mapChecks,seekChecks,periodChecks,positive,negative,first,second,hugeCarriesBits:huge.n.toString(2).length,hugeProbes:large.probes,hugeVisits:large.visits}
 }
 return {factory,check}
}
if(require.main===module)console.log(JSON.stringify(G16Spectrum().check(),(_,v)=>typeof v==="bigint"?v.toString():v,2));
module.exports=G16Spectrum();
