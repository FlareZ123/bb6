"use strict";
// Finite abstract inverse of whole even-to-even phases for all nine variants.
// Abstract alphabet 0..4 plus 5 meaning any natural gap >=5.
const std=require("./odd-rank.js"),ext=require("./odd-rank-extended.js");
const K=6,variants=std.variants.concat(ext.variants);
function prefix(w){
 const n=w.length,tr=[];
 for(let i=0;i<n;i++)tr.push(Array.from({length:K},(_,g)=>g===w[i]?i+1:n+1));
 tr.push(Array(K).fill(n),Array(K).fill(n+1));
 return {tr,acc:Array.from({length:n+2},(_,i)=>i===n)};
}
const EMPTY={tr:[Array(K).fill(0)],acc:[false]},EVEN=prefix([2,0]),ODD=prefix([3]);
const empty=D=>!D.acc.some(Boolean);
function run(D,w,q=0){for(let g of w)q=D.tr[q][Math.min(g,5)];return q}
const accepts=(D,w)=>D.acc[run(D,w)];
function minimize(D){
 const {tr,acc}=D,n=tr.length;let cl=acc.map(Number),m;
 while(true){
  const M=new Map(),nc=tr.map((row,i)=>{const k=(acc[i]?1:0)+":"+row.map(j=>cl[j]).join(",");if(!M.has(k))M.set(k,M.size);return M.get(k)});
  m=M.size;if(nc.every((x,i)=>x===cl[i]))break;cl=nc;
 }
 const ts=Array(m),as=Array(m);for(let i=0;i<n;i++){ts[cl[i]]=tr[i].map(j=>cl[j]);as[cl[i]]=acc[i]}
 return {tr:ts,acc:as};
}
function prod(A,B,op){
 const n=B.tr.length,Q=[0],M=new Map([[0,0]]),tr=[],acc=[];
 const id=x=>{if(!M.has(x)){M.set(x,Q.length);Q.push(x)}return M.get(x)};
 for(let i=0;i<Q.length;i++){
  const a=Math.floor(Q[i]/n),b=Q[i]%n;
  acc.push(op(A.acc[a],B.acc[b]));
  tr.push(Array.from({length:K},(_,g)=>id(A.tr[a][g]*n+B.tr[b][g])));
 }
 return minimize({tr,acc});
}
const inter=(A,B)=>prod(A,B,(a,b)=>a&&b),union=(A,B)=>prod(A,B,(a,b)=>a||b);
function boundM(D){
 const {tr,acc}=D,R=tr.map(()=>[]),co=acc.slice(),Q=[];
 for(let i=0;i<tr.length;i++){if(co[i])Q.push(i);for(let j of tr[i])R[j].push(i)}
 for(let j=0;j<Q.length;j++)for(let i of R[Q[j]])if(!co[i]){co[i]=true;Q.push(i)}
 let q=run(D,[2,0]),seen=new Set(),m=0,mx=-1;
 while(!seen.has(q)&&co[q]){
  if(acc[q]||tr[q].some((j,g)=>g!==3&&co[j]))mx=m;
  seen.add(q);q=tr[q][3];m++;
 }
 return seen.has(q)?null:mx;
}
function build(f){
 const extended=ext.variants.includes(f),Q=[],M=new Map(),T=[],E=[];
 const id=s=>{let k=JSON.stringify(s);if(!M.has(k)){M.set(k,Q.length);Q.push(s)}return M.get(k)};
 const init=[id(extended?[["A",1],0]:0),id(extended?[["A",1],1]:1)];
 function action(s,g){
  if(extended)return ext.action(f,s,g);
  if(g===null){let w=std.end(f,s);return w===null?[]:[[12,w]]}
  let z=std.action(f,s,g);return z===null?[]:[z];
 }
 const good=s=>extended?s[0][0]==="copy":s===12;
 const clamp=w=>w.map(g=>Math.min(g,5));
 for(let i=0;i<Q.length;i++){
  const s=Q[i];E.push(action(s,null).filter(([u])=>good(u)).map(([,w])=>clamp(w)));
  T.push(Array.from({length:K},(_,g)=>{
   const a=[],seen=new Set();
   // Largest downward shift is 7; all concrete gaps >=13 have
   // identical abstract transition behavior to the representative 13.
   for(let x=g;x<=(g===5?13:g);x++)for(let [u,w0] of action(s,x)){
    const j=id(u),w=clamp(w0),k=j+":"+w.join("");
    if(!seen.has(k)){seen.add(k);a.push([j,w])}
   }
   return a;
  }));
 }
 return {init,T,E};
}
function pre(A,D,odd,limit=2000000){
 const n=D.tr.length,start=A.init[+odd]*n+run(D,odd?[]:[2,0]);
 const Q=[[start]],M=new Map([[String(start),0]]),tr=[],acc=[];
 const id=ss=>{const a=[...ss].sort((a,b)=>a-b),k=a.join(",");if(!M.has(k)){M.set(k,Q.length);Q.push(a)}return M.get(k)};
 for(let i=0;i<Q.length;i++){
  const s=Q[i];acc.push(s.some(x=>A.E[Math.floor(x/n)].some(w=>D.acc[run(D,w,x%n)])));
  let row=[];
  for(let g=0;g<K;g++){
   const ns=new Set();for(let x of s)for(let [u,w] of A.T[Math.floor(x/n)][g])ns.add(u*n+run(D,w,x%n));
   row.push(id(ns));
  }
  tr.push(row);
  if(Q.length>limit)throw Error("preimage state limit (not a proof)");
 }
 return minimize({tr,acc});
}
function previousEven(A,D){
 const m=boundM(D);if(m===null)throw Error("unbounded first counter");
 if(m<0)return EMPTY;
 let P=pre(A,D,false),U=EMPTY;
 for(let j=0;j<=m;j++){
  U=union(U,inter(P,EVEN));
  P=inter(P,ODD);
  if(empty(P))return U;
  if(j<m)P=pre(A,P,true);
 }
 return U;
}
const cleanPrefix=(m,x)=>[2,0,...Array(m).fill(3),4,...Array(x).fill(3),4];
function certify(f,m=12,x=2,maxDepth=8){
 const A=build(f);let D=prefix(cleanPrefix(m,x)),log=[];
 for(let i=0;i<=maxDepth;i++){
  const root=accepts(D,[2,0,2]),b=boundM(D);
  log.push({depth:i,states:D.tr.length,maxCounter:b,root});
  if(root)return {variant:f,m,x,ok:false,reason:"root in overapproximation",log};
  if(empty(D))return {variant:f,m,x,ok:true,log};
  if(b===null||i===maxDepth)return {variant:f,m,x,ok:false,reason:"unbounded or depth limit",log};
  D=previousEven(A,D);
 }
 throw Error("unreachable");
}
if(require.main===module){
 let f=process.argv[2],m=Number(process.argv[3]??12),x=Number(process.argv[4]??2);
 console.log(JSON.stringify((f?[f]:variants).map(v=>certify(v,m,x)),null,2));
}
module.exports={variants,prefix,empty,accepts,minimize,inter,union,boundM,build,pre,previousEven,certify};
