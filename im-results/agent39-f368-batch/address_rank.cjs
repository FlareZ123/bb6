#!/usr/bin/env node
"use strict";
const {batch,rankWindow}=require("./regular_rank.cjs");
// Proof: RegularRankBarrier.md, temporal-limit homogeneous obstruction.
function hBound(N,q){return Math.max(1,Math.min(q,2*(N-q))*Math.floor((2*N-1)/q))}

function rankFast(bits,q,H,extra,start=0) {
 const D=q*(H+1), blocks=H+1+D+extra, mask=(1n<<BigInt(D))-1n;
 if(start+q*blocks>bits.length)throw Error("not enough exact coefficients");
 const W=8, nb=Math.ceil(D/W);
 const groups=Array.from({length:nb},(_,b)=>({shift:BigInt(W*b),n:Math.min(W,D-W*b),count:0,piv:Array(Math.min(W,D-W*b)).fill(0n),tab:null}));
 let row=0n,r=0;
 for(let j=0;j<blocks;j++){
  row=((row<<BigInt(q))&mask)|BigInt("0b"+bits.slice(start+q*j,start+q*(j+1)));
  if(j<=H)continue;
  let x=row,added=false;
  for(let b=nb-1;b>=0&&x;b--){
   let g=groups[b],key=Number((x>>g.shift)&255n);
   if(!key)continue;
   if(g.tab){x^=g.tab[key];continue}
   while(key){
    let i=31-Math.clz32(key);
    if(g.piv[i]){x^=g.piv[i];key=Number((x>>g.shift)&255n);continue}
    g.piv[i]=x;g.count++;r++;added=true;
    if(g.count===g.n){
      g.tab=[0n];for(let k=1;k<2**g.n;k++){let h=31-Math.clz32(k),p=g.piv[h],rest=k^Number((p>>g.shift)&255n);g.tab[k]=p^g.tab[rest]}
    }
    break;
   }
   if(added)break;
  }
  if(r===D)return r;
 }
 return r;
}

function addressTest(bits,N,margin=32){
 const rows=[];
 for(let q=2;q<=N;q*=2){
  let h=hBound(N,q)+1,D=q*(h+1),len=q*(h+1+D+margin);
  const time=Date.now(),rank=rankFast(bits,q,h,margin);
  rows.push({q,h,D,len,rank,ms:Date.now()-time});
 }
 return {N,margin,addressBits:bits.length,excluded:rows.every(r=>r.rank===r.D),rows};
}
function main(n=262144,N=64,margin=32){
 if(!Number.isSafeInteger(n)||n<=0||!Number.isInteger(Math.log2(n)))throw Error("n must be dyadic");
 const [p,s,E,j]=batch(1n,"",n);
 if(j!==n)throw Error("Stopped after "+j);
 const word=p.toString(2),bits=word.slice(0,n);
 return {n,j,s,E,d:word.length-1,...addressTest(bits,N,margin)};
}
if(require.main===module) console.log(JSON.stringify(main(...process.argv.slice(2).map(Number)),null,2));
module.exports={hBound,rankFast,addressTest,main};
