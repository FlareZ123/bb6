"use strict";
// Counted refinement of odd-rank-extended.js; finite graph certificates
// for arbitrary natural input gaps (high-gap tail is affine).
const M=require("./odd-rank-extended.js");
const variants=M.variants;
function scanCost(f,[p,D],g){
 if(p==="copy")return 0;
 if(p==="A")return g===0||g===1?3:4;
 if(p==="2")return g===0?5:4;
 if(p==="20")return 0;
 if(p==="F"){
  if(g===0)return 0;
  if(f==="0LE"){
   if(g===1||g===2)return 2;
   return 8+scanCost(f,["A",1],g===null?null:g-3);
  }
  return g===1||g===2?3:4;
 }
 if(["B0","B+","E+","L0","L1","L2"].includes(p))return g===0?5:4;
 if(p==="F1")return 4;
 if(["B00","B+0","E+0","L00","L10","L20"].includes(p))return 0;
 throw Error("unhandled scan phase "+p);
}
function pair(a,d,b){
 if(d===1)return b===1?[[a+1],a+4]:[[2,...Array(b-2).fill(0),a-1],a+9*b-5];
 if(d===2&&a>=2)return [[2,...Array(b).fill(0),a-2],a+9*b+10];
 throw Error("invalid pair");
}
function action(f,[s,p],g){
 let z=M.scan(f,s,g);if(z===null)return [];
 let [u,t,ex,tail]=z,paths=[[p,[],scanCost(f,s,g)]];
 for(let [r,d] of t){
  let next=[];
  for(let [b,w,c] of paths){
   if(b===0){if(d===1)next.push([r,w,c])}
   else{
    let [v,k]=pair(r+1,d,b);next.push([0,w.concat(v),c+k]);
    if(d===2){let [v,k]=pair(1,1,b);next.push([r,w.concat(v),c+k])}
   }
  }
  paths=next;
 }
 let out=[];
 for(let [b,w,c] of paths){
  if(ex!==null){
   if(b===0||ex[1]===2&&ex[0]<2)continue;
   let [v,k]=pair(ex[0],ex[1],b);
   out.push([[u,0],w.concat(v,tail),c+k]);
  }else out.push([[u,b],w.concat(tail),c]);
 }
 return out;
}
function evaluate(f,G){
 let paths=[[[["A",1],0],[2,0],18],[[["A",1],1],[],6]];
 let s=["A",1],sc=0;
 for(let g of G.concat([null])){
  sc+=scanCost(f,s,g);
  let z=M.scan(f,s,g);
  if(z===null)return {G:null,cost:sc};
  s=z[0];
  paths=paths.flatMap(([t,w,c])=>action(f,t,g).map(([u,v,k])=>[u,w.concat(v),c+k]));
 }
 paths=paths.filter(([[s]])=>s[0]==="copy");
 if(paths.length!==1)throw Error("nonunique counted path "+JSON.stringify([f,G,paths]));
 return {G:paths[0][1],cost:paths[0][2]};
}
// Each edge is [from,to,input span,primitive cost]. High g>=12
// has identical control/cost; it can only increase the input span.
function graph(f,mode){
 const halt=mode==="halt",states=[halt?["A",1]:[["A",1],mode==="odd"?1:0],null],ids=new Map([[JSON.stringify(states[0]),0]]),edges=[];
 function id(s){let k=JSON.stringify(s);if(!ids.has(k)){ids.set(k,states.length);states.push(s)}return ids.get(k)}
 for(let i=0;i<states.length;i++){
  const t=states[i];if(t===null)continue;
  if(halt){
   for(let g=0;g<=12;g++){
    let z=M.scan(f,t,g),c=scanCost(f,t,g);
    if(z===null)edges.push([i,1,g+1,c]);
    else if(z[0][0]!=="copy")edges.push([i,id(z[0]),g+1,c]);
   }
  }else{
   for(let g of [null,...Array.from({length:13},(_,i)=>i)]){
    for(let [u,w,c] of action(f,t,g)){
     if(g===null){if(u[0][0]==="copy")edges.push([i,1,0,c])}
     else edges.push([i,id(u),g+1,c]);
    }
   }
  }
 }
 const co=new Set([1]);for(let prev=-1;prev!==co.size;){prev=co.size;for(let [i,j] of edges)if(co.has(j))co.add(i)}
 return {states,co,edges:edges.filter(([i,j])=>co.has(i)&&co.has(j)),initial:halt?0:mode==="odd"?6:18};
}
function certify(f,mode,num,den=1){
 const {states,co,edges,initial}=graph(f,mode),d=Array(states.length).fill(Infinity);d[0]=-den*initial;
 const weight=(s,c)=>num*s-den*c;
 for(let i=0;i<co.size-1;i++){let changed=false;for(let [a,b,s,c] of edges)if(d[a]+weight(s,c)<d[b]){d[b]=d[a]+weight(s,c);changed=true}if(!changed)break}
 for(let [a,b,s,c] of edges)if(!Number.isSafeInteger(d[a])||!Number.isSafeInteger(d[b])||d[b]>d[a]+weight(s,c))return null;
 if(!Number.isSafeInteger(d[1])||d[0]!==-den*initial)throw Error("bad terminal/start");
 return {f,mode,num,den,beta:-d[1],states:co.size,edges:edges.length,potential:[...co].sort((a,b)=>a-b).map(i=>[i,d[i]])};
}
const bounds={"1LC":[29,212,126,13,-21,29,165],"0LC":[32,142,126,12,-18,32,156],"0LE":[33,225,216,14,-24,33,333]};
function receipt(){
 const certificates=[],polynomials=[];
 for(let f of variants){
  const [num,be,bo,hn,hb,a,b]=bounds[f];
  for(let [mode,n,beta] of [["even",num,be],["odd",num,bo],["halt",hn,hb]]){
   const z=certify(f,mode,n,6);
   if(!z||z.beta!==beta)throw Error("clock certificate failed");
   certificates.push(z);
  }
  // 36*c <= Q(s+delta)-Q(s) for even/odd, delta>=5/3.
  for(let [delta,beta] of [[5,be],[3,bo]]){
   if(2*a*delta<6*num||a*delta*delta+b*delta<6*beta)throw Error("polynomial increment");
  }
  polynomials.push({f,a,b:b+6*hn,constant:36*33-(49*a+7*b)+6*hb});
 }
 return {certificates,polynomials};
}
function tests(){
 const L=require("./section-1LC.js"),D=require("./section-defect.js");
 let n=0,halts=0;
 function check(f,G){
  let z=evaluate(f,G),v=f==="1LC"?L.section1LC(L.pack(G)):D.sectionDefect(f,D.pack(G));
  let out=v.G===null?null:v.G.flatMap(([g,k])=>Array(Number(k)).fill(g));
  if(JSON.stringify(z.G)!==JSON.stringify(out)||BigInt(z.cost)!==v.cost)throw Error("mismatch "+JSON.stringify([f,G,z,out,String(v.cost)]));
  n++;if(out===null)halts++;
 }
 for(let f of variants){
  function visit(G,k){check(f,G);if(k)for(let g=0;g<=5;g++)visit(G.concat(g),k-1)}
  visit([],6);
  let state=42;function rand(k){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%k}
  for(let i=0;i<2000;i++)check(f,Array.from({length:rand(100)},()=>rand(17)));
 }
 return {n,halts};
}
if(require.main===module)console.log(JSON.stringify({...receipt(),diagnostics:tests()},null,2));
module.exports={scanCost,action,evaluate,graph,certify,receipt,tests};
