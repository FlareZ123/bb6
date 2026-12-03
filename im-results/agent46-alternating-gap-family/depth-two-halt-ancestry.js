"use strict";
const ex=require("./inverse-exact-range.js"),ab=require("./inverse-even.js"),cert=require("./depth-two-first-phase-certificate.json");
function targets(f,K){
 const out=[];
 for(const c of cert.find(z=>z.f===f).cells)for(const [y,ray,kind] of c.row){
  if(kind!=="halt")continue;
  const w=[2,0,...Array(c.m).fill(3),4,...Array(c.x).fill(3),4,...Array(y).fill(3),2],D=ex.prefix(w,K);
  D.tr[w.length]=Array(K).fill(w.length+1);
  if(ray)D.tr[w.length-1][3]=w.length-1;
  if(c.xRay)throw Error("unexpected x ray");
  out.push({m:c.m,x:c.x,y,ray,D});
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
function certify(f,max=135){
 const exact=ex.variants.includes(f),A=(exact?ex:ab).build(f),K=A.T[0].length,E=ex.prefix([2,0],K),O=ex.prefix([3],K);let R=ex.union(E,O),root=ex.prefix([2,0,2],K);root.tr[3]=Array(K).fill(4);
 const T=targets(f,K),closed=Array(T.length).fill(null),log=[];
 for(let i=0;i<=max;i++){
  if(i)R=ex.inter(R,ex.union(root,ex.image(A,R,500000)));
  for(let j=0;j<T.length;j++)if(closed[j]===null&&!intersects(R,T[j].D))closed[j]=i;
  if(i%5===0||closed.every(x=>x!==null)||i===max)log.push({i,states:R.tr.length,closed:closed.filter(x=>x!==null).length});
  if(closed.every(x=>x!==null))break;
 }
 return {f,alphabet:exact?"exact 0..4":"0..4,H>=5",log,closed:T.map(({m,x,y,ray},i)=>({m,x,y,ray,depth:closed[i]}))};
}
module.exports={targets,intersects,certify};
if(require.main===module)console.log(JSON.stringify(certify(process.argv[2]||"0RE",Number(process.argv[3]||135)),null,2));
