"use strict";
// Prefix affine index for sparse G16 words (k=c-2, add preceding carry).
const mod=(x,m)=>((x%m)+m)%m;
const inv5=[0n,1n,3n,2n,4n];
function indexWord(w,X){
 if(X<2n)throw Error("bound below ordinary state domain");
 const cap=X+1n;
 const rows=[{q:0n,R:1n,D:1n,z:true,B5:0n,D5:1n,F:0n}];
 const min=x=>x<cap?x:cap;
 for(const ev of w.ev){
   const p=rows[rows.length-1],b=ev.add+ev.k+4n,z=p.q+b,odd=z%2n;
   if(ev.add<0n||ev.k< -2n)throw Error("invalid signal");
   rows.push({q:z/2n,R:odd?p.R:min(p.R+p.D),D:min(p.D*2n),
     z:p.z&&!odd,B5:mod(p.B5+p.D5*b,5n),D5:mod(2n*p.D5,5n),
     F:p.F+ev.add+ev.k+6n});
 }
 function state(j,x){
   if(x<2n||x>X)throw Error("state outside index bound");
   const p=rows[j];if(!p)throw Error("prefix outside index");
   const ceil=p.D<=X?p.q+(x+2n*p.D-p.R-1n)/p.D:
     p.q+1n+(x>p.R?1n:0n);
   const r=mod((x+p.B5)*inv5[Number(p.D5)],5n);
   return ceil+mod(r-ceil,5n);
 }
 function flux(j,x){return x+rows[j].F-state(j,x);}
 function isCarry(j,x){
   if(j<1||j>=rows.length)throw Error("bad carry index");
   const ev=w.ev[j-1];
   return (state(j-1,x)+ev.add+ev.k)%2n===0n;
 }
 function locate(target,x){
   let l=1,r=rows.length;
   while(l<r){const mid=Math.floor((l+r)/2);if(flux(mid,x)<target)l=mid+1;else r=mid;}
   if(l===rows.length||flux(l,x)!==target||!isCarry(l,x))return null;
   return l;
 }
 return {state,flux,isCarry,locate,end:x=>state(rows.length-1,x)+w.tail,rows};
}
function test(){
 let seed=27183n;const rand=n=>{seed=(seed*48271n)%2147483647n;return seed%n;};
 let tests=0,queries=0;
 for(let t=0;t<1000;t++){
   const N=Number(rand(100n)+1n),X=2n+rand(100000n),ev=[];
   for(let j=0;j<N;j++)ev.push({add:rand(100n),k:rand(100n)-2n});
   const w={ev,tail:rand(20n)},idx=indexWord(w,X);
   for(let h=0;h<8;h++){
     const x0=h===0?2n:h===1?X:2n+rand(X-1n);
     let x=x0,F=0n;
     for(let j=1;j<=N;j++){
       const {add,k}=ev[j-1],u=x+add+k+2n,odd=u%2n;
       const next=odd?(u+7n)/2n:u/2n+1n;
       F+=add+k+6n;
       const out=x0+F-next;
       if(idx.state(j,x0)!==next||idx.flux(j,x0)!==out||idx.isCarry(j,x0)!==!odd)throw Error("prefix mismatch");
       if(idx.locate(out,x0)!==(odd?null:j))throw Error("locate mismatch");
       if(idx.locate(out-1n,x0)!==null && idx.flux(idx.locate(out-1n,x0),x0)!==out-1n)throw Error("bad locate");
       x=next;queries++;
     }
     if(idx.end(x0)!==x+w.tail)throw Error("tail mismatch");
     tests++;
   }
 }
 return {tests,queries,seed:String(seed)};
}
module.exports={indexWord,test};
if(require.main===module)console.log(JSON.stringify(test()));
