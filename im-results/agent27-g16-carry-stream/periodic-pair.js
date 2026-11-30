"use strict";
// Exact family classification; grouped mass u = addition + CarryStream.c + 4.
// See PeriodicPairClassification.md. Arithmetic except loop indices is BigInt.
function validate(pre,per){
 if(!per.length||pre.concat(per).some(u=>typeof u!=="bigint"||u<4n))throw Error("need nonempty period and masses >=4");
}
function v2(x){if(x===0n)return null;if(x<0n)x=-x;let n=0;while(x%2n===0n){x/=2n;n++}return n}
function mod(x,m){return (x%m+m)%m}
function sums(a){let F=0n,W=0n,D=1n;for(const u of a){F+=u;W+=D*u;D*=2n}return {F,W,D}}
function* word(pre,per){yield*pre;while(true)yield*per}
function gateCondition(F,W,D){const M=2n*D-1n;const R=mod(F+1n-2n*W-D,M);return {M,R,j:R>0n&&(R&(R-1n))===0n?v2(R):null}}
function cutoff(pre,per){
 validate(pre,per);
 const B=pre.concat(per).reduce((a,b)=>a>b?a:b),p=pre.length,N=per.length;
 const C=(1n<<BigInt(p+2))+2n, factor=(1n<<BigInt(2*N))*B;
 let K=Math.max(1,p,N-1),lhs=1n<<BigInt(K-N+1);
 while(lhs<=factor*(BigInt(K)+C)){K++;lhs*=2n}
 return K
}
function exceptions(pre,per){
 validate(pre,per);
 const p=pre.length,N=per.length,{F:Fp,W:Wp}=sums(pre),{F:S,W,D}=sums(per),H=D-1n;
 if(W%H)return [];
 const z=W/H,out=[];let Wr=0n,Fr=0n,Dr=1n;
 for(let r=0;r<N;r++){
  if((z+Wr)%Dr)throw Error("integral phase identity");
  const y=(z+Wr)/Dr,num=2n*Wp-(1n<<BigInt(p+1))*z+y-Fp-Fr;
  if(num>=0n&&num%S===0n){const q=num/S,k=BigInt(p+r)+q*BigInt(N);if(k>0n)out.push({k,j:k,q,r})}
  Wr+=Dr*per[r];Fr+=per[r];Dr*=2n;
 }
 return out
}
function classify(pre,per){
 const K=cutoff(pre,per),out=[];let k=0,F=0n,W=0n,D=1n;
 for(const u of word(pre,per)){
  if(++k===K)break;
  F+=u;W+=D*u;D*=2n;
  const c=gateCondition(F,W,D);
  if(c.j!==null)out.push({k:BigInt(k),j:BigInt(c.j)});
 }
 for(const e of exceptions(pre,per))if(e.k>=BigInt(K))out.push(e);
 return {K,candidates:out.sort((a,b)=>a.k<b.k?-1:a.k>b.k?1:0)}
}
function firstEven(pre,per,x){
 validate(pre,per);if(x<4n)throw Error("invalid prepared pair");
 const {W:Wp,D:Dp}=sums(pre),{W,D}=sums(per),H=D-1n;
 const t=H*(x-3n+Wp)-Dp*W;
 const v=v2(t);return v===null?null:1+v
}
function selftest(){
 let seed=123456789;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 let tests=0,hits=0,maxK=0,exceptionsCount=0,exHits=0,formulaTests=0,firstEvenTests=0,example=null;
 for(let it=0;it<1000;it++){
  const pre=Array.from({length:rnd(6)},()=>BigInt(4+rnd(40))),per=Array.from({length:1+rnd(8)},()=>BigInt(4+rnd(40)));
  const K=cutoff(pre,per),ex=exceptions(pre,per);exceptionsCount+=ex.length;maxK=Math.max(K,maxK);
  let F=0n,W=0n,D=1n,k=0;
  for(const u of word(pre,per)){
   if(++k>K+20)break;
   F+=u;W+=D*u;D*=2n;
   const o=gateCondition(F,W,D);tests++;
   if(o.j!==null){hits++;if(k>=K&&!ex.some(e=>e.k===BigInt(k)))throw Error("late counterexample");if(k>=K)exHits++}
   const residue=mod(-W-3n*(D-1n)+D/2n,D),x=residue+2n*D;
   if(firstEven(pre,per,x)!==k)throw Error("2-adic first even");firstEvenTests++;
   let xx=x,yy=x-3n,i=0;
   for(const u0 of word(pre,per)){
    const r=xx+u0-6n;
    if(++i===k){
     if(r%2n)throw Error("expected even");
     const Q=yy+r/2n+2n;if(Q%o.M!==o.R)throw Error("gate formula");
     if(o.j!==null){let power=1n<<BigInt(o.j);while(power<Q)power<<=BigInt(k+1);if((power-Q)%o.M)throw Error("progression")}
     formulaTests++;break;
    }
    if(r%2n===0n)throw Error("expected odd");xx=(r+9n)/2n;yy+=(r+3n)/2n;
   }
  }
  for(const e of ex)if(e.k<=10000n){
   let i=0n,F=0n,W=0n,D=1n;for(const u of word(pre,per)){F+=u;W+=D*u;D*=2n;if(++i===e.k)break}
   const o=gateCondition(F,W,D);if(o.j===null||BigInt(o.j)!==e.k)throw Error("exception false");
   if(!example)example={pre,per,k:e.k,K};
  }
 }
 return {runs:1000,tests,hits,maxK,exceptionsCount,exHits,formulaTests,firstEvenTests,example}
}
if(require.main===module)console.log(JSON.stringify(selftest(),(_,v)=>typeof v==="bigint"?v.toString():v,2));
module.exports={sums,gateCondition,cutoff,exceptions,classify,firstEven,selftest};
