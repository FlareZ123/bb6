"use strict";
// Small numeric witnesses for an empty periodic prepared-pair candidate set.
// The driver description (p,N and a mass bound B) must be independently justified.
function bitlen(x){return x===0n?0:x.toString(2).length}
function mod(x,m){return (x%m+m)%m}
function power(x){return x>0n&&(x&(x-1n))===0n}
function* word(pre,per){yield*pre;while(true)yield*per}
function cutoff(p,N,B){
 const base=2*N+p+2+bitlen(B);let K=base;
 while(K<base+bitlen(BigInt(K+1)))K=base+bitlen(BigInt(K+1));
 return K;
}
function proveEmpty(pre,per,B){
 if(!per.length)throw Error("nonempty period required");
 const p=pre.length,N=per.length;
 if(B===undefined){B=0n;for(const a of [pre,per])for(const u of a)if(u>B)B=u}
 const K=cutoff(p,N,B),h=bitlen(BigInt(K)*B+1n),hb=bitlen(B);
 let k=0,W=0n,F=0n,D=1n,carry=0n,previous=0,down=null;
 const prefix=[];
 for(const u of word(pre,per)){
   if(++k>=K)break;
   if(u<4n||u>B)throw Error("bad mass bound");
   W+=D*u;F+=u;D*=2n;const bit=Number((carry+u)&1n);carry=(carry+u)/2n;
   const R=mod(F+1n-2n*W-D,2n*D-1n);
   prefix.push(u);
   if(power(R))return {empty:false,k,R};
   if(k>h&&previous===1&&bit===0){down=k;break}
   previous=bit;
 }
 // A down transition at positions down-1,down excludes all later k<K.
 // If none occurred, the prefix must have exhausted k<K.
 if(down===null&&prefix.length!==K-1)throw Error("prefix incomplete");
 let periodPrefix=[],zero=null;carry=0n;
 for(let i=0;i<N;i++){
   const u=per[i];if(u<4n||u>B)throw Error("bad mass bound");
   const bit=Number((carry+u)&1n);carry=(carry+u)/2n;periodPrefix.push(u);
   if(i>=hb&&bit===0){zero=i;break}
 }
 if(zero===null)return {empty:null,reason:"need exact weighted-period divisibility",p,N,B,K,h,hb,down,prefix,periodPrefix};
 return {empty:true,p,N,B,K,h,hb,down,zero,prefix,periodPrefix};
}
module.exports={proveEmpty,cutoff};
