"use strict";
// G16 alternate exact state representation by positional prefix coordinates.
// Implements the equations in PositionalRecurrence.md, not sparse carry lifting.
// All arithmetic is BigInt; returns a hit rather than evaluating a hit transition.
function prefix(digits){
  let v=6n;
  return digits.map((a,i)=>v+=a*(1n<<BigInt(i)));
}
function unprefix(v){
  return v.map((a,i)=>(a-(i?v[i-1]:6n))/(1n<<BigInt(i)));
}
function exactHalf(a){if(a&1n)throw Error("nonintegral half");return a/2n;}
function step(v){
  let m=v.length,n=m-1,V=v[n];
  if(n<1||V<1n)throw Error("invalid positional state");
  let j=0,Q=V;
  while(j<n&&!(Q&1n)){Q/=2n;j++;}
  let out=[],sum=0n;
  if(j<n){
    for(let i=0;i<=j;i++){
      sum+=v[i];out.push(exactHalf(12n+sum+(i===j?5n*(1n<<BigInt(j)):0n)));
    }
    const delta=exactHalf(sum+12n+3n*(1n<<BigInt(j)));
    for(let i=j+1;i<m;i++)out.push(v[i]+delta);
    return {v:out,hit:false};
  }
  let odd=Q,k=0;
  while(!(odd&1n)){odd/=2n;k++;}
  if(odd===1n)return {hit:true,P:Q-2n,odd,v2:k};
  for(let i=0;i<n;i++){sum+=v[i];out.push(exactHalf(12n+sum));}
  let w=out[n-1];
  for(let i=0;i<k;i++){w+=V/2n;out.push(w);}
  const B=1n<<BigInt(n+k);
  w+=B*((odd+5n)/2n);out.push(w);
  w+=2n*B*((odd-1n)/2n);out.push(w);
  if(2n*w!==12n+sum+BigInt(k+3)*V+3n*B)throw Error("top positional identity");
  return {v:out,hit:false,P:Q-2n,odd,v2:k};
}
if(require.main===module){
  const steps=Number(process.argv[2]||30000);
  let v=prefix([9n,10n]);
  for(let t=1;t<=steps;t++){
    const r=step(v);
    if(r.P!==undefined)console.log(JSON.stringify({t,P:r.P.toString(),odd:r.odd.toString(),hit:r.hit,m:v.length}));
    if(r.hit)break;
    v=r.v;
  }
}
module.exports={prefix,unprefix,step};
