"use strict";
// Exact regular source-prefix languages for freshly emitted noninitial 203.
// H=12 represents each concrete g>=12.
const M=require("./separated-factor-all.js"),R=require("./inverse-exact-range.js");
const K=13,MARK=[2,0,3],variants=M.variants;
const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
function mask(w){
 let m=0;
 for(let j=1;j<=3;j++)if(eq(w.slice(-j),MARK.slice(0,j)))m|=1<<(j-1);
 return m;
}
function build(f,K0=K){
 const start=M.starts(f).map(t=>[t,[]]),Q=[],idmap=new Map(),tr=[],ac=[],final=[new Set(),new Set(),new Set()];
 function key(s){return JSON.stringify(s)}
 function id(ss){
  let a=[...new Map(ss.map(x=>[key(x),x])).entries()].sort((a,b)=>a[0].localeCompare(b[0])).map(x=>x[1]),k=key(a);
  if(!idmap.has(k)){idmap.set(k,Q.length);Q.push(a)}
  return idmap.get(k);
 }
 id(start);
 for(let i=0;i<Q.length;i++){
  const S=Q[i],a=S.reduce((m,s)=>m|(s[0]===null?s[1]:0),0);ac.push(a);
  tr.push(Array.from({length:K0},(_,g)=>{
   let next=[];
   for(let [t,w] of S){
    if(t===null)continue;
    for(let [u,o] of M.edges(f,t,g)){
     let z=w.concat(o.map(([a])=>Math.min(a,4))).slice(-3);
     if(M.copy(f,u)){
      const m=mask(z);
      if(m){next.push([null,m]);for(let j=0;j<3;j++)if(m&(1<<j))final[j].add(g)}
     }else next.push([u,z]);
    }
   }
   return id(next);
  }));
 }
 return {variant:f,alphabet:K0,rawStates:Q.length,final:final.map(s=>[...s].sort((a,b)=>a-b)),
  languages:[0,1,2].map(j=>R.minimize({tr,acc:ac.map(x=>!!(x&(1<<j)))}))};
}
function run(D,w){let q=0;for(let g of w)q=D.tr[q][Math.min(g,D.tr[0].length-1)];return D.acc[q]}
const B=[2,0,...Array(19).fill(3),2,0,3,3,3,3,4,3];
function birth(L,G,P=B){
 if(!eq(P.slice(0,3),MARK)||P.length<4)throw Error("requires 203 and a nonempty following word");
 for(let j=1;j<=3;j++)for(let i=0;i<=G.length;i++){
  if(run(L[j-1],G.slice(0,i))&&eq(G.slice(i,i+P.length-j),P.slice(j)))return true;
 }
 return false;
}
function direct(f,G,P){
 for(let t of M.starts(f)){
  let paths=[[t,[]]];
  for(let g of G)paths=paths.flatMap(([t,w])=>M.edges(f,t,g).map(([u,o])=>[u,w.concat(o)]));
  for(let [t,w] of paths)for(let [u,o] of M.edges(f,t,null)){
   if(!M.copy(f,u))continue;
   let z=w.concat(o);
   for(let k=0;k+P.length<=z.length;k++)if(!z[k][1]&&eq(z.slice(k,k+P.length).map(x=>x[0]),P))return true;
  }
 }
 return false;
}
function check(){
 const all=[];
 let seed=812031,rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
 for(let f of variants){
  const A=build(f),rows=A.languages.map(x=>x.tr.length);
  if(!eq(A.final[2],f==="1LC"?[4,8]:[4]))throw Error("third birth seam discrepancy "+f);
  let count=0,positive=0;
  for(let k=0;k<2000;k++){
   let P=MARK.concat(Array.from({length:rnd(4)+1},()=>rnd(5)));
   let G=Array.from({length:rnd(9)},()=>rnd(17));
   if(k%2===0){let j=1+rnd(3);G.push(...P.slice(j),...Array.from({length:rnd(3)},()=>rnd(6)))}
   let x=birth(A.languages,G,P),y=direct(f,G,P);
   if(x!==y)throw Error(JSON.stringify({f,G,P,x,y}));
   count++;if(x)positive++;
  }
  all.push({variant:f,rawStates:A.rawStates,minimizedStates:rows,final:A.final,diagnostics:count,positive});
 }
 return all;
}
if(require.main===module)console.log(JSON.stringify(check(),null,2));
module.exports={build,birth,direct,check,B};
