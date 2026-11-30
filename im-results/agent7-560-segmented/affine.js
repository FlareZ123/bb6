// Exact symbolic execution for n = M*k+r, k>=1.  No sampled
// extrapolation. Every test is uniform on that entire affine ray,
// or the procedure refuses the class. The arithmetic model is the
// published segmented rule table plus the proved paired-one sweep.
"use strict";
const A=(a,b=0n)=>[BigInt(a),BigInt(b)];
const K=x=>A(0n,x);
const add=(x,y)=>A(x[0]+y[0],x[1]+y[1]);
const sub=(x,y)=>A(x[0]-y[0],x[1]-y[1]);
const mul=(x,y)=>{if(x[0]&&y[0])throw Error("nonaffine product");return A(x[0]*y[1]+x[1]*y[0],x[1]*y[1])};
const at=(x,k)=>x[0]*k+x[1];
function eq(x,y){const d=sub(x,y);if(!d[0])return !d[1];if(d[0]>0n&&at(d,1n)>0n||d[0]<0n&&at(d,1n)<0n)return false;throw Error("nonuniform equality")}
function ge(x,y){const d=sub(x,y);if(d[0]>=0n&&at(d,1n)>=0n)return true;if(d[0]<=0n&&at(d,1n)<0n)return false;throw Error("nonuniform inequality")}
function same(x,y){return x[0]===y[0]&&x[1]===y[1]}
function half(x){if(x[0]%2n)throw Error("nonuniform parity");let b=(x[1]-(x[1]%2n+2n)%2n)/2n;return A(x[0]/2n,b)}
function parity(x){return sub(x,mul(K(2n),half(x)))}
function constant(x){if(x[0])throw Error("nonconstant tail");return x[1]}
const z0=K(0n),one=K(1n),two=K(2n),three=K(3n);
const p00=[z0,z0],p01=[z0,one];
function nextOddClass(M,r,tail,limit=500){
 if(M%2n||r%2n!==1n||M+r<5n)throw Error("invalid odd ray");
 let mode="C",L=[],R=[],first=true;
 const eql=(x,y)=>Array.isArray(x[0])?same(x[0],y[0])&&same(x[1],y[1]):same(x,y);
 const push=(S,x,k=one)=>{if(eq(k,z0))return;if(!ge(k,one))throw Error("negative count");if(S.length&&eql(S[0][0],x))S[0]=[x,add(S[0][1],k)];else S.unshift([x,k])};
 function pop(S){const [x,c]=S[0];const d=sub(c,one);if(eq(d,z0))S.shift();else S[0]=[x,d];return x}
 function inc(S,d){if(S.length){const x=pop(S);push(S,add(x,d))}}
 for(let i=tail.length-1;i>=0;i--)push(L,K(tail[i]));push(L,A(M,r));
 for(let steps=0;steps<limit;steps++){
  if(mode==="C"&&!R.length&&L.length){
   const a=L[0][0],odd=eq(parity(a),one);
   if(odd&&!first){pop(L);const t=[];for(const [p,c] of L){let k=constant(c);if(k>100000n)throw Error("large tail");while(k--)t.push(Number(constant(p)))}return {a,tail:t,steps}}
   if(!odd&&eq(L[0][1],one)&&L[1]&&eq(L[1][0],z0)&&eq(L[1][1],two)&&L[2]&&eq(L[2][0],one)&&ge(L[2][1],two)){
    const k=half(L[2][1]);L[0]=[add(a,mul(K(6n),k)),one];const c=sub(L[2][1],mul(two,k));if(eq(c,z0))L.splice(2,1);else L[2]=[one,c];first=false;continue;
   }
  }
  first=false;
  switch(mode){
  case"a":
   if(!L.length){push(L,z0);mode="b"}
   else if(eq(L[0][0],z0)){const k=L.shift()[1];if(R.length){const [z,o]=pop(R);push(R,[add(z,k),o])}}
   else{const p=pop(L);push(L,sub(p,one));push(L,z0);mode="b"}break;
  case"b":
   if(!R.length)mode="C";
   else{const [z,o]=R[0][0];if(eq(z,z0)){const c=R.shift()[1];inc(L,mul(c,add(o,two)))}else if(eq(z,one)){pop(R);push(L,z0);push(R,[z0,o])}else{pop(R);push(R,[sub(z,two),o]);mode="C"}}break;
  case"C":case"c":
   if(!L.length)return {sink:true};
   if(eq(L[0][0],z0)){pop(L);push(R,mode==="C"?p01:p00);mode="a"}
   else if(eq(L[0][0],one)){if(mode==="C"){push(R,p00);mode="D"}else mode="d"}
   else{const p=pop(L);push(L,parity(p));push(R,p00,half(p))}break;
  case"D":
   if(!R.length)mode="c";
   else{const [z,o]=R[0][0];if(!eq(z,z0)){pop(R);push(R,[sub(z,one),o]);mode="c"}else if(eq(o,z0)){const c=R.shift()[1];push(L,one,c)}else{pop(R);push(L,one);if(eq(o,one))mode="d";else push(R,[z0,sub(o,two)])}}break;
  case"d":
   if(!R.length){push(R,[one,z0]);mode="a"}
   else{const [z,o]=R[0][0];if(eq(z,one))return {halt:true};else if(ge(z,two)){pop(R);push(R,[sub(z,two),o]);push(R,[one,z0]);mode="a"}else if(eq(o,z0)){const c=R.shift()[1];push(L,one,c)}else{pop(R);push(L,one);push(R,[z0,sub(o,one)]);mode="D"}}break;
  }
 }
 throw Error("symbolic step budget");
}
module.exports={nextOddClass,at};
