"use strict";
// Exact regular intersection with all bounded depth-three and unbounded lifted
// halt cells. No product DFA is needed for unary rectangular queries.
const ex=require("./inverse-exact-range.js"),ab=require("./inverse-even.js");
const d2=require("./depth-two-first-phase-certificate.json");
function advance(D,q,g,n){for(let i=0;i<n;i++)q=D.tr[q][g];return q}
function rect(D,xs){
 let Q=new Set([advance(D,advance(D,0,2,1),0,1)]);
 for(let i=0;i<4;i++){
  const [n,ray]=xs[i],T=new Set(),g=i===3?2:4;
  for(let q of Q){
   q=advance(D,q,3,n);const seen=new Set();
   while(!seen.has(q)){seen.add(q);T.add(D.tr[q][g]);if(!ray)break;q=D.tr[q][3]}
  }
  Q=T;
 }
 return [...Q].some(q=>D.acc[q]);
}
// Exact intersection with m=a+9k, x=b+2k, y,z fixed, k>=k0.
// Partition the first unary state orbit into a transient and a cycle.
// On each cyclic residue the second run advances by 2*cycleLength.
function correlated(D,{a,b,y,z,k0}){
 let q=advance(D,D.tr[D.tr[0][2]][0],3,a+9*k0),seen=new Map(),seq=[];
 while(!seen.has(q)){seen.set(q,seq.length);seq.push(q);q=advance(D,q,3,9)}
 const start=seen.get(q),period=seq.length-start;
 const accept=r=>D.acc[D.tr[advance(D,D.tr[advance(D,D.tr[r][4],3,y)][4],3,z)][2]];
 for(let j=0;j<seq.length;j++){
  let r=advance(D,D.tr[seq[j]][4],3,b+2*(k0+j));
  if(j<start){if(accept(r))return true;continue}
  const visited=new Set();while(!visited.has(r)){
   if(accept(r))return true;visited.add(r);r=advance(D,r,3,2*period);
  }
 }
 return false;
}
function targets(f,cert){
 if(cert.f!==f||cert.depth!==3)throw Error("wrong depth-three certificate");
 const bounded=cert.cells.filter(c=>c.kind==="halt"&&c.xs.some(x=>x[1])).map(c=>({kind:"bounded",xs:c.xs}));
 const lifted=[];
 for(const c of d2.find(c=>c.f===f).cells)for(const [y,ray,kind] of c.row){
  if(kind!=="halt")continue;
  if(c.xRay||c.m>87)throw Error("unexpected depth-two partition");
  lifted.push({kind:"lifted",xs:[[cert.M+1,true],[c.m,false],[c.x,false],[y,ray]]});
 }
 const params=f==="0RB"?[[228,45,8,0]]:f==="1LA"?[[156,30,5,1],[192,37,7,0]]:[];
 const diagonal=params.map(([a,b,y,z])=>({kind:"diagonal",a,b,y,z,k0:Math.max(0,Math.ceil((cert.M+1-a)/9),Math.ceil((88-b)/2))}));
 return [...bounded,...lifted,...diagonal];
}
function certify(f,cert,max=180,stride=5,limit=500000){
 const exact=ex.variants.includes(f),A=(exact?ex:ab).build(f),K=A.T[0].length;
 let R=ex.union(ex.prefix([2,0],K),ex.prefix([3],K)),root=ex.prefix([2,0,2],K);
 root.tr[3]=Array(K).fill(4);
 const T=targets(f,cert),closed=Array(T.length).fill(null),log=[];
 for(let i=0;i<=max;i++){
  if(i)R=ex.inter(R,ex.union(root,ex.image(A,R,limit)));
  if(i%stride!==0&&i!==max)continue;
  for(let j=0;j<T.length;j++)if(closed[j]===null){
   const c=T[j],hit=c.kind==="diagonal"?correlated(R,c):rect(R,c.xs);
   if(!hit)closed[j]=i;
  }
  const counts={};for(let j=0;j<T.length;j++){let k=T[j].kind;counts[k]??={total:0,excluded:0};counts[k].total++;if(closed[j]!==null)counts[k].excluded++}
  log.push({i,states:R.tr.length,counts});
  if(closed.every(x=>x!==null))break;
 }
 return {f,alphabet:exact?"exact 0..4":"0..4,H>=5",max,stride,log,targets:T.map((c,i)=>({...c,depth:closed[i]}))};
}
module.exports={rect,correlated,targets,certify};
if(require.main===module){
 const f=process.argv[2]||"0RE",cert=require("./depth-three-"+f+"-certificate.json");
 console.log(JSON.stringify(certify(f,cert,Number(process.argv[3]||180),Number(process.argv[4]||5)),null,2));
}
