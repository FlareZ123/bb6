"use strict";
// Quantitative source clock identity, not a frontier search.
const {prefix,step}=require("./positional.js");
function grouped(w,x=0n,b=0n){
 const out=[];
 for(const u of w){const z=x+u,e=z&1n;if(z<2n)throw Error("outside domain");
 x=(z-2n+5n*e)/2n;let c=z-x;if(e)b+=c;else{out.push(b+c);b=0n}}
 return {x,b,out}
}
function charge(w){let A=0n,p=1n;while(w.length){const r=grouped(w);A+=p*(r.x+2n*r.b);p*=2n;w=r.out}return A}
function test(K=256){
 let v=prefix([9n,10n]),C=[41n,55n,70n,122n,165n,179n,194n,248n],w=[25n,18n,75n],checked=0;
 for(let n=0;n<15;n++){const r=step(v);if(r.hit)throw Error("initial source hit");v=r.v}
 for(let k=0;k<K;k++){
  const A=charge(w),F=A+62n;
  for(let s=0;s<8;s++){
   const expect=4n*A+C[s];if(v.at(-1)!==expect)throw Error("source scalar mismatch at "+(15+8*k+s));
   if(s===7&&expect!==4n*F)throw Error("gate mismatch");
   const r=step(v);checked++;
   if(r.hit){if(s!==7||(F&(F-1n))!==0n)throw Error("gate mismatch");return {checked,firstHit:15+8*k+s}}
   v=r.v;
  }
  w.push(64n)
 }
 return {checked,K,constants:C.map(String),firstHit:null}
}
if(require.main===module)console.log(JSON.stringify(test(Number(process.argv[2]||256))));
module.exports={grouped,charge,test};
