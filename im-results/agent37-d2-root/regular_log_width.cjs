// Exact independent arithmetic regression of the rational D-width potential.
// No source-level claim: only the canonical projected row shapes.
"use strict";
const p4=Array.from({length:600},(_,w)=>4n**BigInt(w));
const p3=Array.from({length:600},(_,w)=>3n**BigInt(w));
function Q(q,b) {
  const w=2*q+b,r=3*w+b+3;
  return [p4[w]*729n,p3[w]*BigInt(r)**6n];
}
function check(s,t) {
  let [a,b]=Q(...s), [c,d]=Q(...t);
  if(a<b)a=b;
  // U(t) <= (4/3) max(1,U(s)); the RHS is >=1.
  return 3n*c*b<=4n*a*d;
}
let cases=0,counts={};
function test(label,s,t) {
  cases++;counts[label]=(counts[label]||0)+1;
  if(!check(s,t))throw Error(JSON.stringify({label,s,t}));
}
for(let q=0;q<=128;q++)for(let b=0;b<=128;b++){
  if(q===0&&b!==0)continue;
  const s=[q,b];
  test("B",s,q<=1?[0,0]:[q-1,b]);
  test("A",s,q>0&&(b+1)%3===2?[1,5]:[0,0]);
  if(q===0)test("E seed",s,[1,5]);
  else if(b===0)test("E reset",s,[1,2*q+5]);
  else if(b===2)test("E two",s,[q+1,0]);
  else if(b>=3)test("E triple",s,[q+2,b-3]);
}
console.log({cases,counts,baseE2:String(4n*42n**6n-3n*44n**6n),
  small:String(64n*3n**14n-4n**14n),growth:String(4n**5n-4n*3n**5n)});
