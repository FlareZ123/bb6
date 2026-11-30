/* Independent primitive checks for the exact parametric hazard derivation
 * in HazardFamily.md. This is corroboration, not its universal proof. */
const pre=(n,x)=>((x+1n)<<BigInt(n))-1n;
const run=(n,g,x)=>pre(n,x<<BigInt(g));
const B=(n,x)=>{for(let i=0;i<n;i++)x=run(8,2,x);return x};
function check(P){
 let count=0;
 for(let a=0;a<6;a++)for(let b=0;b<6;b++)for(const t of [1n,3n,15n,255n,123456789n]){
   let s=B(a,run(20,2,B(b,run(6,2,run(4,2,run(4,1,t))))));
   let q=P.primitive(s),expected=802+242*a+136*b;
   let w1=B(a+1,run(4,2,run(4,2,B(b,run(8,4,run(8,1,t))))));
   let w2=B(a+1,run(12,2,B(b,run(8,4,run(8,1,t)))));
   if(q.haltQuery!==expected||q.marks.length!==3||q.marks[1][0]!==372+106*(a+b)||q.marks[1][1]!==w1.toString()||q.marks[2][0]!==604+212*a+106*b||q.marks[2][1]!==w2.toString())throw Error("hazard family discrepancy "+[a,b,t]);
   count++;
 }
 let direct=0;
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let m=0;m<5;m++)for(const t of [1n,15n,37n]){
   const h=run(6*m+2,1,t),x=run(8,4,h);
   for(const [s,k] of [[B(a,h),28+30*a+14*m],[B(a,run(12,2,B(b,x))),154+30*(a+b)+14*m]]){
     const q=P.primitive(s);if(q.haltQuery!==k)throw Error("direct hazard discrepancy "+[a,b,m,t]);
     direct++;
   }
 }
 return {count,formula:"802+242*a+136*b",direct,directFormulas:["28+30*a+14*m","154+30*(a+b)+14*m"]};
}
module.exports={check};
if(typeof require!=="undefined"&&require.main===module)console.log(check(require("./ordinary_certificate")));
