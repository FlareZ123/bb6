// Construct and certify a consistent affine ray of prepared halting inputs.
"use strict";
const {nextOdd}=require("./accelerate");
const {nextOddClass,at}=require("./affine");
function findPath(){
 let Q=[{tail:[],path:[]}],seen=new Set([""]);
 for(let i=0;i<Q.length;i++){
   const {tail,path}=Q[i];
   for(const n of [101n,103n,105n,107n]){
     const s=nextOdd(n,tail,2000);
     let M=4n,r,a;
     for(;M<=64n;M*=2n){
       r=n%M;
       try{
         a=nextOddClass(M,r,tail);
         if(a.halt===s.halt&&a.sink===s.sink&&(!s.n||
           a.a&&a.tail.join(",")===s.tail.join(",")&&at(a.a,n/M)===s.n))break;
       }catch(_){}
     }
     if(M>64n)continue;
     const edge={tail,M,r,a};
     if(s.halt)return [...path,edge];
     if(s.n&&!seen.has(s.tail.join(","))){
       seen.add(s.tail.join(","));
       Q.push({tail:s.tail,path:[...path,edge]});
     }
   }
 }
 throw Error("no path");
}
function compose(path){
 let startA=2n,startB=1n,a=2n,b=1n;
 for(let i=0;i<path.length;i++){
   const {M,r,a:q}=path[i];
   let t;
   for(let j=0n;j<M;j++)if((a*j+b)%M===r){t=j;break}
   if(t===undefined)throw Error("incompatible edge "+i);
   let P=1n;while(a*P%M!==0n)P*=2n;
   startB+=startA*t;startA*=P;b+=a*t;a*=P;
   if(q.halt)return {startA,startB,finalA:a,finalB:b,epochs:i+1};
   if(!q.a||a%M||(b-r)%M)throw Error("not a uniform affine class");
   b=q.a[0]*((b-r)/M)+q.a[1];a=q.a[0]*(a/M);
 }
 throw Error("nonterminal path");
}
function verify(){
 const path=findPath(),ray=compose(path);
 // Independently replay every edge on the final ray n=startA*k+startB, k>=1.
 let a=ray.startA,b=ray.startB,tail=[];
 for(let i=0;i<path.length;i++){
   const {M,r}=path[i];
   if(a%M||b%M!==r||(a+b-r)/M<1n)throw Error("ray not in class");
   const q=nextOddClass(M,r,tail);
   if(q.halt){
     if(i+1!==path.length||a!==ray.finalA||b!==ray.finalB)throw Error("final mismatch");
     return {...ray,path:path.map(({tail,M,r})=>({tail,M,r}))};
   }
   if(!q.a||q.tail.join(",")!==path[i+1].tail.join(","))throw Error("tail mismatch");
   b=q.a[0]*((b-r)/M)+q.a[1];a=q.a[0]*(a/M);tail=q.tail;
 }
 throw Error("no halt");
}

// Exhaust all 32 odd residues modulo 64 for every abstract tail before
// the first halting depth. Monotonicity keeps every n>=65 in the domain.
function minimumDepth(){
 let Q=[{tail:[],depth:0}],seen=new Set([""]),classes=0;
 for(let i=0;i<Q.length;i++){
   const {tail,depth}=Q[i];
   for(let r=1n;r<64n;r+=2n){
     const q=nextOddClass(64n,r,tail);classes++;
     if(q.halt)return {minimum:depth+1,tail,r:Number(r),classes,states:Q.length};
     if(q.sink)continue;
     if(!q.a||q.a[0]<64n||q.a[0]+q.a[1]<64n+r)throw Error("ray outside inductive domain");
     const key=q.tail.join(",");
     if(!seen.has(key)){seen.add(key);Q.push({tail:q.tail,depth:depth+1});}
   }
 }
 return {never:true,classes,states:Q.length};
}
if(require.main===module)console.log(JSON.stringify({ray:verify(),minimum:minimumDepth()},(_,x)=>typeof x==="bigint"?x.toString():x,2));
module.exports={verify,minimumDepth};
