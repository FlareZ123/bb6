#!/usr/bin/env node
"use strict";
// Exact binary-polynomial batch recurrence, transcribed from batched.py.
// For proof of the rank test see RegularRankBarrier.md.
// Run: node regular_rank.cjs [n=65536] [N=31] [margin=32] [sentinel=1]
// No dependencies; integer arithmetic only.
const memo = new Map();
function bitLen(x){if(x===0n)return 0;let h=x.toString(16);return (h.length-1)*4+32-Math.clz32(parseInt(h[0],16))}

function parity(x){for(let k=1;k<bitLen(x);k*=2)x^=x>>BigInt(k);return Number(x&1n)}

function mulX(x,e){while(e){const k=e&-e;x^=x<<BigInt(k);e-=k}return x}

function divX(x){let y=x>>1n;for(let j=1;j<bitLen(x);j*=2)y^=y>>BigInt(j);if((y^(y<<1n))!==x)throw Error("inexact division");return y}

function ev(p,w){
 if(w===null)return null;
 const key=p+":"+w;if(memo.has(key))return memo.get(key);
 let i=0,q=p,out="";
 if(p===0||p===2){let b=p===2;while(i<w.length&&"UV".includes(w[i])){if(w[i]==="U")out+=b?"U":"V";else if(b){out+="UV";b=false}else b=true;i++}q=b?2:0}
 else {while(i<w.length&&"UV".includes(w[i]))i++;out="V".repeat(i)}
 let x=w[i]??"Z",r=w.slice(i+1),z;
 const pre=(a,b)=>b===null?null:a+b;
 const add4=g=>{if(g===null)return null;let j=0;while(g[j]==="U")j++;const y=g[j];if(!["V","B","b"].includes(y))throw Error(g);return "U".repeat(j+(y==="B"?2:1))+({V:"B",B:"b",b:"V"}[y])+g.slice(j+1)};
 if(q===0)z=x==="Z"?"V":x==="B"?pre("V",ev(1,r)):x==="C"?"U"+r:"C"+r;
 else if(q===2)z=x==="Z"?"UB":x==="B"||x==="b"?pre("U"+x,ev(0,r)):add4(ev(0,ev(1,r)));
 else if(q===1)z=x==="Z"?"V":x==="B"?"VC"+r:x==="C"?ev(3,r):ev(2,r);
 else z=x==="Z"?"VVC":x==="B"?pre("V",ev(1,ev(2,r))):x==="b"?pre("V",ev(1,ev(1,r))):null;
 let result=pre(out,z);memo.set(key,result);return result;
}

function one(P,s){let p=1-parity(P),w=ev(p?2:0,s);if(w===null)return null;let t=w.replace(/^[UV]*/,""),m=w.length-t.length,v=m?BigInt("0b"+w.slice(0,m).replace(/U/g,"0").replace(/V/g,"1")):0n;let q=divX(p?P:(P<<1n)^1n);return [(q<<BigInt(m))^v,t,m+1-p]}

function batch(P,s,n){
 if(n<=16){let E=0;for(let j=0;j<n;j++){let r=one(P,s);if(r===null)return [P,s,E,j];P=r[0];s=r[1];E+=r[2]}return [P,s,E,n]}
 let k=2**Math.floor(Math.log2(n/2)),high=P>>BigInt(k);
 for(let j=k;j<bitLen(P);j*=2)high^=high>>BigInt(j);
 let low=P^high^(high<<BigInt(k));
 if(bitLen(low)>k)throw Error("bad remainder");
 let [a,t,E,j]=batch(low,s,k);
 a^=mulX(high,k-j)<<BigInt(E);
 if(j<k)return [a,t,E,j];
 let [b,u,F,l]=batch(a,t,n-k);
 return [b,u,E+F,k+l];
}

function rankWindow(bits,q,H,extra,start){
 let D=q*(H+1),blocks=H+1+D+extra,mask=(1n<<BigInt(D))-1n;
 let p=new Array(D).fill(0n),rank=0,row=0n;
 for(let j=0;j<blocks;j++){
   row=((row<<BigInt(q))&mask)|BigInt("0b"+bits.slice(start+q*j,start+q*(j+1)));
   if(j<=H)continue;
   let x=row;
   while(x!==0n){let k=bitLen(x)-1;if(p[k])x^=p[k];else{p[k]=x;rank++;break}}
   if(rank===D)return rank;
 }
 return rank;
}

function census(bits,N,extra){
 let H=2*N-1,rows=[],S=0;
 for(let q=1;q<=N;q*=2){if(N&q)S+=q*q;const D=q*(H+1),len=q*(H+1+D+extra);let min=D,failed=[],count=0;for(let st=0;st+len<=bits.length;st+=len){let r=rankWindow(bits,q,H,extra,st);count++;if(r<min)min=r;if(r<D)failed.push([st,r])}rows.push({q,D,len,count,min,failed:failed.slice(0,10),failCount:failed.length})}
 return {N,extra,wordLength:bits.length,limit:2*((H+1)*(S+N)+extra*N)+N,rows};
}

function main(n=65536,N=31,extra=32,includeSentinel=true){
 let [P,s,E,j]=batch(1n,"",n);
 if(j!==n)throw Error("Stopped at "+j);
 let word=P.toString(2),bits=includeSentinel?word:word.slice(1);
 return {n,degree:word.length-1,suffix:s,E,addressLow256:BigInt("0b"+word.slice(0,256).split("").reverse().join("")).toString(16),includeSentinel,...census(bits,N,extra)};
}
if(require.main===module) {
 const [n,N,extra,includeSentinel]=process.argv.slice(2).map(Number);
 console.log(JSON.stringify(main(n,N,extra,includeSentinel===undefined?true:Boolean(includeSentinel)),null,2));
}
module.exports={bitLen,parity,mulX,divX,ev,one,batch,rankWindow,census,main};
