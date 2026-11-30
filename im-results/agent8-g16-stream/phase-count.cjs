"use strict";
// G16 grouped-word carry-count certificate, dependency-free regression.
function checkPhaseCounts(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const pot2={"01":2,"02":1,"03":1,"04":0,"12":1,"13":0,"14":0,"23":0,"24":0,"34":0};
 const pot4={"0123":2,"0124":1,"0134":1,"0234":0,"1234":0};
 const step=(S,p)=>S.map(r=>(3*r+2*p)%5).sort((a,b)=>a-b);
 const weight=(S,p)=>S.filter(r=>(r+p)%2===0).length;
 let edges=0;
 for(const [m,pot,c] of [[2,pot2,3],[4,pot4,5]])for(const key of Object.keys(pot))for(let p=0;p<2;p++){const S=key.split("").map(Number),T=step(S,p).join("");assert(2*weight(S,p)-c<=pot[T]-pot[key],"potential");edges++}
 let seed=0x5d1980c3;
 function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 function f(a,s){const x=a+s;return x/2n+(x%2n===0n?2n:5n)}
 function F(a,ss){let c=0;for(let s of ss){if((a+s)%2n===0n)c++;a=f(a,s)}return [a,c]}
 const totals={1:0,2:0,4:0,5:0};let phaseChecks=0,allWords=0;
 function check(ss,a){
  const k=ss.length,D=1n<<BigInt(k);let W=0n;
  for(let i=0;i<k;i++)W+=(ss[i]+4n)<<BigInt(i);
  let L=(W+D-2n)/(D-1n);
  const seen=new Map(),seq=[];let x=a;
  while(!seen.has(x)){seen.set(x,seq.length);seq.push(x);x=F(x,ss)[0];assert(seq.length<1000,"convergence")}
  const cyc=seq.slice(seen.get(x)),m=cyc.length;totals[m]++;assert([1,2,4,5].includes(m),"cycle order");
  if(cyc.some(a=>a>L+4n)){assert(m===1&&W%(D-1n)===0n&&cyc[0]===L+5n,"upper endpoint");L++}
  let S=cyc.map(a=>Number(a-L)).sort((a,b)=>a-b),S0=S.join("");
  assert(S.every(r=>r>=0&&r<5)&&new Set(S).size===m,"rank envelope");
  let C=0,l=L,states=cyc.slice();
  for(let s of ss){const p=Number((l+s)%2n),T=step(S,p);
    const l2=(l+s+1n)/2n+2n;
    C+=weight(S,p);
    states=states.map(a=>f(a,s));
    assert(states.map(a=>Number(a-l2)).sort((a,b)=>a-b).join("")===T.join(""),"phase permutation");
    S=T;l=l2;phaseChecks++;
  }
  assert(l===L&&S.join("")===S0,"closed envelope cycle");
  assert(C===cyc.reduce((z,a)=>z+F(a,ss)[1],0),"carry aggregate");
  const bound=m===1?k:m===2?Math.floor(3*k/2):m===4?Math.floor(5*k/2):3*k-1;
  assert(C<=bound,"carry bound");assert(m===1||(m===2?k%4===2:m===4?k%2===1:k%4===0),"order by k");
  allWords++;
 }
 for(let k=1;k<=5;k++){const n=4**k;for(let j=0;j<n;j++){let v=j,ss=[];for(let i=0;i<k;i++){ss.push(BigInt(v%4));v=Math.floor(v/4)}for(let a of [3n,8n,23n,100n])check(ss,a)}}
 for(let i=0;i<6000;i++){let k=1+rnd(41),ss=Array.from({length:k},()=>BigInt(rnd(251)));check(ss,BigInt(3+rnd(10000)))}
 function bound(k){return k%4n===0n?3n*k-1n:k%4n===2n?3n*k/2n:5n*k/2n}
 let K=1n,depths=[K.toString()];for(let d=1;d<=100;d++){let max=0n;for(let i=0n;i<4n;i++)if(K>i){const b=bound(K-i);if(b>max)max=b}K=max;depths.push(K.toString());if(d>=5)assert(K===5n+42n*3n**BigInt(d-5),"closed depth bound")}
 return {edges,allWords,phaseChecks,totals,depthBounds:depths.slice(0,11),depth100:depths[100]}
}
console.log(JSON.stringify(checkPhaseCounts(),null,2));
