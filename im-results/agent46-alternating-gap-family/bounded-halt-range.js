"use strict";
// Exact all-time exclusion of bounded autonomous halt cylinders.
const {build,prefix,union,inter,image,empty,variants:exactVariants}=require("./inverse-exact-range.js");
const {build:buildAbstract}=require("./inverse-even.js");
const {expectedHalt}=require("./three-counter-affine.js");
function targets(K=5){
 const out=[];
 for(let m=0;m<90;m++)for(let x=0;x<18;x++)for(let y=0;y<=5;y++)if(expectedHalt(m,x,y)){
  const w=[2,0,...Array(m).fill(3),4,...Array(x).fill(3),4,...Array(y).fill(3),4],D=prefix(w,K);
  if(y===5)D.tr[w.length-1][3]=w.length-1;
  out.push({m,x,y,D});
 }
 return out;
}
function intersects(A,B){
 const n=B.tr.length,Q=[0],seen=new Set(Q);
 for(let i=0;i<Q.length;i++){
  const p=Math.floor(Q[i]/n),q=Q[i]%n;if(A.acc[p]&&B.acc[q])return true;
  for(let g=0;g<A.tr[0].length;g++){const j=A.tr[p][g]*n+B.tr[q][g];if(!seen.has(j)){seen.add(j);Q.push(j)}}
 }
 return false;
}
function certify(variant,max=130){
 const exact=exactVariants.includes(variant),A=(exact?build:buildAbstract)(variant),K=A.T[0].length,E=prefix([2,0],K),O=prefix([3],K);let R=union(E,O),root=prefix([2,0,2],K);root.tr[3]=Array(K).fill(4);
 const T=targets(K),closed=Array(T.length).fill(null),log=[];
 for(let i=1;i<=max;i++){
  R=inter(R,union(root,image(A,R,500000)));
  if(i%5===0||i===max){
   for(let j=0;j<T.length;j++)if(closed[j]===null&&!intersects(R,T[j].D))closed[j]=i;
   log.push({i,states:R.tr.length,closed:closed.filter(x=>x!==null).length});
   if(closed.every(x=>x!==null))break;
  }
 }
 return {variant,alphabet:exact?"exact 0..4":"0..4,H>=5",scope:"bounded m<=89 autonomous halting prefix cells; y=5 means y>=5",log,closed:T.map(({m,x,y},i)=>({m,x,y,depth:closed[i]}))};
}
module.exports={targets,intersects,certify};
if(require.main===module)console.log(JSON.stringify(certify(process.argv[2]||"0RE",Number(process.argv[3]||130)),null,2));
