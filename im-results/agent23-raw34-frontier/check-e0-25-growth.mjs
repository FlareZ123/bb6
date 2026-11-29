#!/usr/bin/env node
// Independent physical tape check of the paper-level recurrence in
// C1ZeroLEE0Code25-growth.md. This is not the all-time proof.
const cases=[[17993,18,14,17,11,18,0],[18086,18,14,23,11,16,0],[18023,4,18,17,8,20,4],[18024,16,18,17,8,20,2],[18026,23,18,17,8,20,0],[18108,4,18,23,8,18,4],[18109,16,18,23,8,18,2],[18111,23,18,23,8,18,0],[17463,23,18,14,8,20,0],[17631,23,18,20,8,18,0]];
const word=n=>"1".repeat(n);
function run(p,q,L,R,k){
 let t=new Set();
 for(let i=0;i<L.length;i++)if(L[i]==="1")t.add(-i-1);
 for(let i=0;i<R.length;i++)if(R[i]==="1")t.add(i);
 let h=0;
 for(let i=0;i<k;i++){
  let a=p[2*q+Number(t.has(h))];
  if(a<2)throw Error("undefined at "+i);
  let c=a-2;
  if(c>=12)t.add(h);else t.delete(h);
  h+=c%12>=6?1:-1;q=c%6;
 }
 let l="",r="";
 for(let i=h-1;i>=Math.min(h,...t);i--)l+=t.has(i)?"1":"0";
 for(let i=h;i<=Math.max(h-1,...t);i++)r+=t.has(i)?"1":"0";
 return [q,l.replace(/0+$/,""),r.replace(/0+$/,"")];
}
function eq(x,y){if(JSON.stringify(x)!==JSON.stringify(y))throw Error(JSON.stringify({x,y}))}
let checks=0;
for(const [id,a,e,f,z,entry,d] of cases){
 const p=[21,a,22,0,11,6,16,23,25,e,f,z],pair=e===14,left=f===17||f===14;
 const gate=n=>pair?[0,"",word(2*n)+"01"]:[5,"1",word(2*n)+"01"];
 eq(run(p,0,"","",entry),gate(2));checks++;
 for(let n=1;n<=40;n++){
  const [q,l,r]=gate(n);
  eq(run(p,q,l,r,2*n*n+(6+d)*n+(left?9:7)),gate(n+1));checks++;
 }
 for(let j=1;j<=15;j++)for(let r=1;r<=15;r++){
  eq(run(p,5,word(j),word(2*r)+"0"+word(j),4*r+1+d),[5,word(j+1),word(2*r-2)+"0"+word(j+1)]);checks++;
 }
 for(let j=1;j<=40;j++){
  eq(run(p,5,word(j),"0"+word(j),3*j+(pair?(left?4:2):(left?6:4))),pair?[0,"",word(2*j)+"01"]:[5,"1",word(2*j)+"01"]);checks++;
 }
}
console.log(JSON.stringify({checks,rows:cases.length,allPassed:true}));
