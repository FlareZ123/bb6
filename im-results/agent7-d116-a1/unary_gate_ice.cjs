"use strict";
// First-gateway restricted search using the source-checked protective envelope.
const I=require("./unary_ice.cjs"),rules=I.rules;
const rows=[
 [1,2,3,4,5,6],[7,8,9,10,11,12],[1,2,3,4,5,6],
 [7,13,9,10,11,12],[1,2,3,4,5,6],[1,2,3,4,5,6],
 [1,2,3,4,5,6],[7,14,9,10,11,12],[7,15,9,4,16,6],
 [7,17,9,10,11,12],[7,15,9,10,11,12],[7,15,9,10,11,12],
 [7,15,9,10,11,12],[18,2,3,4,5,6],[7,15,9,10,19,12],
 [7,15,9,10,11,12],[1,2,3,4,5,6],[20,15,9,10,11,12],
 [7,21,9,10,11,12],[7,15,9,10,11,12],[7,15,9,10,11,12],
 [7,15,9,4,16,6],[7,15,9,10,19,12]
];
// Correct the explicit source table's state 20.
rows[20]=[7,22,9,10,11,12];
const head=[6,0,1,2,3,4,5,0,1,2,3,4,5,1,1,1,4,1,0,4,0,1,1];
const valid=new Set([0,2,3,4,5,6,8,13,16,21]),p10=new Set([8,14,21,22]),gate=new Set([16,19,21,22]);
function product(P,side){
 const chars=side==="L"?"#bl":"$rc",A=I.automaton(P,chars),nodes=[],idx=new Map(),go=[];
 const id=(a,b,c)=>{const k=a+"|"+b+"|"+c;if(!idx.has(k)){idx.set(k,nodes.length);nodes.push([a,b,c]);go.push(new Map());}return idx.get(k);};
 // Left b=0..5 current run, 6=empty, 7=before anchor, 8=invalid.
 // Right b=completed suffix summary, c=current count (-1 empty,-2 before anchor,-3 invalid).
 const start=side==="L"?id(0,7,0):id(0,0,-2);
 function step(p,x){
  if(go[p].has(x))return go[p].get(x);
  const [a,b,c]=nodes[p];let b2=b,c2=c;
  if(side==="L"){
   if(b===7&&x==="#")b2=6;
   else if(x==="b"&&(b===6||b>=1&&b<=5))b2=0;
   else if(x==="l"&&b<=5)b2=Math.min(5,b+1);
   else b2=8;
  }else{
   if(c===-2&&x==="$"){b2=0;c2=-1;}
   else if(x==="c"&&c>=-1){b2=c===-1?b:rows[b][c];c2=0;}
   else if(x==="r"&&c>=0)c2=Math.min(5,c+1);
   else c2=-3;
  }
  const j=id(A.nodes[a].go.get(x),b2,c2);go[p].set(x,j);return j;
 }
 function read(p,w){for(let i=w.length-1;i>=0;i--)p=step(p,w[i]);return p;}
 const root=read(start,side==="L"?"#":"$"),ctx=[root],seen=new Set(ctx);
 for(let i=0;i<ctx.length;i++){
  const p=ctx[i],[a,b,c]=nodes[p];
  const next=side==="L"?(b===6?"b":b===0?"l":"bl"):(c===-1?"c":"rc");
  for(const x of next){const j=step(p,x);if(!seen.has(j)){seen.add(j);ctx.push(j);}}
 }
 function rsum(q){const [a,b,c]=nodes[q];return c===-1?0:c>=0?rows[b][c]:-1;}
 return {nodes,read,start,root,ctx,rsum,has:(q,w)=>A.has(nodes[q][0],w)};
}
function abstract(P,{maxPairs=2000000,maxMs=7000}={}){
 const start=Date.now(),A=product(P.L,"L"),B=product(P.R,"R");
 const trans=rules.map(r=>{
  const lm=new Map(),rm=new Map();
  function add(m,x,y){if(!m.has(x))m.set(x,new Set());m.get(x).add(y);}
  for(const p of r.a.endsWith("#")?[A.start]:A.ctx)add(lm,A.read(p,r.a),A.read(p,r.c));
  for(const p of r.b.endsWith("$")?[B.start]:B.ctx)add(rm,B.read(p,r.b),B.read(p,r.d));
  return {lm,rm};
 });
 const nodes=[],idx=new Map(),parent=[];
 function node(m,l,r,p=null){
  const lh=A.nodes[l][1],q=B.rsum(r);
  if(q<0||lh===7||lh===8)return -1;
  if(m==="A"&&(![1,3,6].includes(lh)||!valid.has(q)||(head[q]===2&&lh!==3)))return -1;
  if(m==="E"&&(lh===0||!valid.has(q)||head[q]===2||(p10.has(q)&&lh!==3)))return -1;
  // X is an internal unary transfer. Its left word may end in b.
  const key=m+"|"+l+"|"+r;if(idx.has(key))return idx.get(key);const i=nodes.length;idx.set(key,i);nodes.push([m,l,r]);parent.push(p);return i;
 }
 node("A",A.root,B.root);
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>maxPairs||Date.now()>start+maxMs)return {status:"LIMIT",pairs:nodes.length,expanded:i,states:[A.nodes.length,B.nodes.length]};
  const [m,l,r]=nodes[i],q=B.rsum(r);
  if(m==="A"&&gate.has(q)){
   const bad=P.bad.find(b=>b.m===m&&B.has(r,b.p));if(!bad)throw Error("gate flag mismatch");
   let k=i,path=[];while(parent[k]){const [j,t]=parent[k];path.push(t);k=j;}path.reverse();return {status:"BAD_ADMITTED",pairs:nodes.length,expanded:i,states:[A.nodes.length,B.nodes.length],bad,path};
  }
  for(let t=0;t<rules.length;t++){
   const s=rules[t],{lm,rm}=trans[t];if(s.m!==m||!lm.has(l)||!rm.has(r))continue;
   for(const l2 of lm.get(l))for(const r2 of rm.get(r))node(s.n,l2,r2,[i,t]);
  }
 }
 return {status:"CLOSED",pairs:nodes.length,states:[A.nodes.length,B.nodes.length],certificate:{L:[...P.L],R:[...P.R],bad:P.bad,nodes}};
}
function run({maxRounds=1000,maxMs=10000,maxPairs=2000000,initial=null}={}){
 const start=Date.now(),P=initial||I.init(true),rows=[];
 P.bad=[{m:"A",p:"rrrrcrcc"},{m:"A",p:"rccrcrrc"}];
 for(let round=0;round<=maxRounds;round++){
  const r=abstract(P,{maxPairs,maxMs:maxMs-Date.now()+start});
  let row={round,...r,path:undefined,certificate:undefined,depth:r.path?.length,predicates:[P.L.size,P.R.size]};rows.push(row);
  if(r.status!=="BAD_ADMITTED")return {...r,rows,ms:Date.now()-start,refinement:{L:[...P.L],R:[...P.R],bad:P.bad}};
  if(round===maxRounds||Date.now()-start>maxMs)return {status:"LIMIT_ROUNDS",rows,ms:Date.now()-start,refinement:{L:[...P.L],R:[...P.R],bad:P.bad}};
  const k=I.refine(P,r);Object.assign(row,k);if(!k.added)throw Error("no refinement "+JSON.stringify(r));
 }
}
module.exports={product,abstract,run,head,valid,p10,gate};
if(require.main===module){
 const [maxRounds=1000,maxMs=10000,maxPairs=2000000]=process.argv.slice(2).map(Number);
 const s=run({maxRounds,maxMs,maxPairs});
 if(s.certificate)require("fs").writeFileSync("unary-gate-ice-cert.json",JSON.stringify(s.certificate));
 if(s.refinement)require("fs").writeFileSync("unary-gate-ice-refinement.json",JSON.stringify(s.refinement));
 console.log(JSON.stringify({...s,certificate:undefined,refinement:undefined},null,2));
}
