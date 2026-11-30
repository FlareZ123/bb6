// Certified chunked orbit search: only low bits determine a return class;
// the full exact integer is reconstructed once per block of returns.
"use strict";
const {nextOdd}=require("./accelerate");
const {nextOddClass}=require("./affine");
function rule(r,tail){
 const q=nextOddClass(64n,r,tail);
 if(!q.a)return q;
 if(q.a[0]<64n||q.a[0]+q.a[1]<64n+r)throw Error("no monotone ray");
 let p=q.a[0],c=64n*q.a[1]-p*r,s=6;
 while(s&&p%2n===0n&&c%2n===0n){p/=2n;c/=2n;s--;}
 if(!s)throw Error("noncontracting rule precision");
 return {p,c,s,tail:q.tail};
}
function search(N=10000000,W=2048,deadline=Infinity,probe=false){
 let n=5n,tail=[],cache=new Map(),i=0,maxTail=0;
 while(i<N&&n<64n){
   const t=nextOdd(n,tail);if(!t.n)return {i,terminal:t};n=t.n;tail=t.tail;i++;
 }
 let chunks=0,best=-1,witness=null;
 while(i<N&&Date.now()<deadline){
   let S=0,P=1n,C=0n,x=n&((1n<<BigInt(W))-1n);
   while(i<N&&S<=W-(probe?43:6)){
     if(probe&&!tail.length){
       const H=(1n<<43n)-1n,first=2893089970569n;
       const targets=((x-first)&((1n<<33n)-1n))===0n
         ? [513678088585n,694066715017n,first,7110747855241n,7797942622601n]
         : [first]; // all five residues share their low 33 bits
       for(const target of targets){
         let y=(x-target)&H,v=0;
         while(v<43&&!(y&1n)){v++;y>>=1n;}
         if(v>best){best=v;witness={i,residue:String(x&H),bitsLower:n.toString(2).length,v,target:String(target)};}
         if(v===43)return {i,match:true,best,witness};
       }
     }
     const r=x&63n,key=tail.join(",")+":"+r;
     let q=cache.get(key);if(!q){q=rule(r,tail);cache.set(key,q);}
     if(!q.p)return {i,terminal:q,n:((P*n+C)>>BigInt(S)).toString(),tail};
     if(S+q.s>W)break;
     x=(q.p*x+q.c)>>BigInt(q.s);
     C=q.p*C+(q.c<<BigInt(S));P*=q.p;S+=q.s;
     x&=(1n<<BigInt(W-S))-1n;
     tail=q.tail;i++;maxTail=Math.max(maxTail,tail.length);
   }
   n=(P*n+C)>>BigInt(S);chunks++;
 }
 return {i,chunks,best,witness,classes:cache.size,maxTail,bits:n.toString(2).length,tail,nMod64:Number(n&63n)};
}
if(require.main===module)console.log(JSON.stringify(search(Number(process.argv[2]??10000000),Number(process.argv[3]??2048),Infinity,process.argv[4]==='probe'),null,2));
module.exports={search};
