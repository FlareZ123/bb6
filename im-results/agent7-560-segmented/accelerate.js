// #560: arithmetic acceleration of upstream segmented rules at commit
// 745c4e27153c4f748f3304625e65228bec127145.
// C(odd n :: tail, []) -> next such entry, or a sink.
// Run-length stacks avoid allocation of the growing unary blocks.
"use strict";
function nextOdd(n,tail,limit=500){
  let mode="C",L=[],R=[],steps=0;
  const key=x=>Array.isArray(x)?x.join(","):String(x);
  const push=(A,x,k=1n)=>{if(k<=0n)return;if(A.length&&key(A[0][0])===key(x))A[0][1]+=k;else A.unshift([x,k])};
  function pop(A){let x=A[0][0];if(--A[0][1]===0n)A.shift();return x}
  const add=(A,d)=>{if(A.length){let a=pop(A);push(A,a+d)}};
  for(let i=tail.length-1;i>=0;i--)push(L,BigInt(tail[i]));
  push(L,n);let first=true;
  for(;steps<limit;steps++){
    if(mode==="C"&&R.length===0&&L.length){
      const a=L[0][0];
      if(a%2n&&!first){pop(L);let tail=[];for(let [p,c] of L){if(c>100000n)return {bad:"tail too long",p:String(p),c:String(c)};while(c--)tail.push(Number(p))}return {n:a,tail,steps}}
      // proven bulk rule C(2k :: 0 :: 0 :: 1 :: 1 :: T, [])
      // -> C((2k+6) :: 0 :: 0 :: T, []).
      if(a%2n===0n&&L[0][1]===1n&&L[1]?.[0]===0n&&L[1][1]===2n&&L[2]?.[0]===1n&&L[2][1]>=2n){
        let k=L[2][1]/2n;L[0][0]+=6n*k;L[2][1]-=2n*k;if(L[2][1]===0n)L.splice(2,1);first=false;continue;
      }
    }
    first=false;
    switch(mode){
      case"a":if(!L.length){L=[[0n,1n]];mode="b"}else if(L[0][0]===0n){let k=L.shift()[1];if(R.length){let[z,o]=pop(R);push(R,[z+k,o])}}else{let p=pop(L);push(L,p-1n);push(L,0n);mode="b"}break;
      case"b":if(!R.length)mode="C";else {let[z,o]=R[0][0];if(z===0n){let c=R.shift()[1];add(L,c*(o+2n))}else if(z===1n){pop(R);push(L,0n);push(R,[0n,o])}else{pop(R);push(R,[z-2n,o]);mode="C"}}break;
      case"C":case"c":if(!L.length)return {sink:true};else if(L[0][0]===0n){pop(L);push(R,[0n,mode==="C"?1n:0n]);mode="a"}else if(L[0][0]===1n){if(mode==="C"){push(R,[0n,0n]);mode="D"}else mode="d"}else{let p=pop(L);push(L,p%2n);push(R,[0n,0n],p/2n)}break;
      case"D":if(!R.length)mode="c";else{let[z,o]=R[0][0];if(z){pop(R);push(R,[z-1n,o]);mode="c"}else if(o===0n){let c=R.shift()[1];push(L,1n,c)}else{pop(R);push(L,1n);if(o===1n)mode="d";else push(R,[0n,o-2n])}}break;
      case"d":if(!R.length){push(R,[1n,0n]);mode="a"}else{let[z,o]=R[0][0];if(z===1n)return {halt:true};else if(z>=2n){pop(R);push(R,[z-2n,o]);push(R,[1n,0n]);mode="a"}else if(o===0n){let c=R.shift()[1];push(L,1n,c)}else{pop(R);push(L,1n);push(R,[0n,o-1n]);mode="D"}}break;
    }
  }
  return {bad:"limit",steps,mode,L:L.map(x=>x.map(String)),R:R.map(x=>x.map(String))}
}
module.exports={nextOdd};
