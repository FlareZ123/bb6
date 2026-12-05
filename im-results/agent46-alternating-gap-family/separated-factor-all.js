"use strict";
// Finite marked-output product. For an occurrence of 20g after the
// optional initial marker, detect any subsequent non-copy output symbol.
const S=require("./odd-rank.js"),E=require("./odd-rank-extended.js");
const variants=[...S.variants,...E.variants];
const standard=f=>S.variants.includes(f);
const starts=f=>standard(f)?[0,1]:[[["A",1],0],[["A",1],1]];
const copy=(f,t)=>standard(f)?t===12:t[0][0]==="copy";
function edges(f,t,g){
 if(standard(f)){
  const z=g===null?S.end(f,t):S.action(f,t,g);
  if(z===null)return [];
  const [u,w]=g===null?[12,z]:z;
  return [[u,w.map(a=>[a,copy(f,t)])]];
 }
 return E.action(f,t,g).map(([u,w])=>[u,w.map(a=>[a,copy(f,t)])]);
}
// NFA state 0 restarts matching at every symbol; state 3 witnesses
// an occurrence of 20g with g>=cut; state 4 witnesses its violation.
function step(q,[a,c],cut){
 const r=[0];
 if(q===0&&a===2)r.push(1);
 if(q===1&&a===0)r.push(2);
 if(q===2&&a>=cut)r.push(3);
 if(q===3&&!c)r.push(4);
 if(q===4)r.push(4);
 return r;
}
function feed(q,w,cut){
 let ss=[q];
 for(const a of w)ss=[...new Set(ss.flatMap(s=>step(s,a,cut)))];
 return ss;
}
// For monitor purposes every >=12 input is equivalent to 12:
// all guards stabilize, and the varying emitted gaps are >2.
// The adjacent high-gap check below is a diagnostic of that algebraic fact.
const cls=w=>w.map(([a,c])=>[Math.min(a,3),c]);
function certify(f,cut){
 const Q=[],seen=new Set();
 function add(t,q,path,out,odd){
  const k=JSON.stringify([t,q]);
  if(!seen.has(k)){seen.add(k);Q.push({t,q,path,out,odd});}
 }
 // Do not feed the distinguished initial even marker to the monitor.
 starts(f).forEach((t,i)=>add(t,0,[],i?[]:[[2,false],[0,false]],!!i));
 let traversed=0;
 for(let i=0;i<Q.length;i++){
  const {t,q,path,out,odd}=Q[i];
  const high=g=>JSON.stringify(edges(f,t,g).map(([u,w])=>[u,cls(w)]));
  if(high(12)!==high(13))throw Error("high gap discrepancy "+f);
  for(const g of [null,...Array.from({length:13},(_,i)=>i)])
   for(const [u,w] of edges(f,t,g))for(const v of feed(q,w,cut)){
    traversed++;
    if(g===null){
     if(copy(f,u)&&v===4)return {variant:f,cut,ok:false,path,out:out.concat(w),odd,states:Q.length,traversed};
    }else add(u,v,path.concat(g),out.concat(w),odd);
   }
 }
 return {variant:f,cut,ok:true,states:Q.length,traversed};
}
if(require.main===module){
 const rows=variants.map(f=>certify(f,standard(f)?0:2));
 if(rows.some(r=>!r.ok))throw Error("claimed bound failed");
 const sharp=E.variants.map(f=>certify(f,1));
 if(sharp.some(r=>r.ok))throw Error("missing sharpness witness");
 console.log(JSON.stringify({rows,sharp},null,2));
}
module.exports={variants,certify,edges,starts,copy};
