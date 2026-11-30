"use strict";
// Linear bit-stream classification of all possible first-even lengths.
// Implements PeriodicPairClassification.md without growing a bigint at each k.
function bitlen(x){return x===0n?0:x.toString(2).length}
function mod(x,m){return (x%m+m)%m}
function powerExponent(x){return x>0n&&(x&(x-1n))===0n?bitlen(x)-1:null}
function* word(pre,per){yield*pre;while(true)yield*per}
function validate(pre,per){
 if(!per.length)throw Error("empty period");let B=0n;
 for(const a of [pre,per])for(const u of a){if(typeof u!=="bigint"||u<4n)throw Error("invalid grouped mass");if(u>B)B=u}
 return B
}
function cutoffFast(p,N,B){
 const base=3*N+p+1+bitlen(B);let K=base;
 while(K<base+bitlen(BigInt(K+1)))K=base+bitlen(BigInt(K+1));
 if(!Number.isSafeInteger(K))throw Error("length limit");
 return K;
}
// W_k = 2^k*h_k + l_k; each step permanently fixes one new low bit.
function sumsLinear(a){
 let h=0n,F=0n;const bits=new Array(a.length);
 for(let i=0;i<a.length;i++){F+=a[i];h+=a[i];bits[a.length-1-i]=h%2n?"1":"0";h>>=1n}
 return {F,W:BigInt("0b"+h.toString(2)+bits.join("")),D:1n<<BigInt(a.length)}
}
function exceptionsFast(pre,per){
 const p=pre.length,N=per.length,{F:Fp,W:Wp,D:Dp}=sumsLinear(pre),{F:S,W,D}=sumsLinear(per),H=D-1n;
 if(W%H)return [];
 const z=W/H,A=2n*Wp-2n*Dp*z-Fp,rem=mod(A,S),q0=(A-rem)/S;
 const out=[];let y=z,Fr=0n;
 for(let r=0;r<N;r++){
   const delta=rem+y-Fr;
   if(delta%S===0n){const q=q0+delta/S,k=BigInt(p+r)+q*BigInt(N);if(q>=0n&&k>0n)out.push({k,j:k,q,r})}
   if((y+per[r])%2n)throw Error("integral periodic phase failed");
   y=(y+per[r])/2n;Fr+=per[r];
 }
 if(y!==z)throw Error("period integral fixed point failed");
 return out;
}
function firstEvenFast(pre,per,x){
 const {W:Wp,D:Dp}=sumsLinear(pre),{W,D}=sumsLinear(per),H=D-1n;
 let t=H*(x-3n+Wp)-Dp*W;
 if(t===0n)return null;if(t<0n)t=-t;
 return bitlen(t&-t);
}
function* prefixCandidates(pre,per,K,B){
 const h=bitlen(BigInt(K)*B+1n),H=1n<<BigInt(h);
 let carry=0n,F=0n,low=0n,k=0,ones=0,down=0,prev=0;
 for(const u of word(pre,per)){
   if(++k>=K)return;
   F+=u;carry+=u;
   const bit=Number(carry&1n);carry>>=1n;
   let j=null;
   if(k<h){
     if(bit)low+=1n<<BigInt(k);
     const D=1n<<BigInt(k),M=2n*D-1n;
     j=powerExponent(mod(F+1n-carry-low-D,M));
   }else{
     const n=k-h,S=F-carry;
     if(S>=H)throw Error("fixed low-bit bound");
     // Before this step, ones/down describe bits h,...,k-1 of 2*l_k.
     // A high exponent requires low=S and a zero top bit above 0*1*.
     if(bit===0&&low===S&&down===0)j=k-ones;
     // Small exponent requires high word exactly 2^(k-h) or one less.
     if(j===null&&bit===1&&ones===0)j=powerExponent(S-low);
     if(j===null&&bit===0&&ones===n){
       const e=powerExponent(H+S-low);if(e!==null&&e<h)j=e;
     }
     if(k>h&&prev===1&&bit===0)down++;
     ones+=bit;prev=bit;
   }
   if(j!==null)yield {k:BigInt(k),j:BigInt(j)};
 }
}
function classifyFast(pre,per){
 const B=validate(pre,per),K=cutoffFast(pre.length,per.length,B);
 const candidates=[...prefixCandidates(pre,per,K,B)];
 for(const e of exceptionsFast(pre,per))if(e.k>=BigInt(K))candidates.push(e);
 return {K,candidates:candidates.sort((a,b)=>a.k<b.k?-1:a.k>b.k?1:0)}
}
module.exports={classifyFast,cutoffFast,sumsLinear,exceptionsFast,firstEvenFast,prefixCandidates};
