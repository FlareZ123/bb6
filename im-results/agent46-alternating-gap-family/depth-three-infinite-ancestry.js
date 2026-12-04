"use strict";
// Targeted exact previous-even ancestry for infinite depth-three halt cells.
// Every R contains every reachable canonical word, by construction.
// Every previousEven contains every actual previous even boundary.
const ex=require("./inverse-exact-range.js");
const cert=require("./depth-three-0RE-certificate.json");
function target(c){
 const w=[2,0],loops=[];
 for(let i=0;i<4;i++){const [n,ray]=c.xs[i];for(let j=0;j<n;j++)w.push(3);if(ray)loops.push(w.length);w.push(i===3?2:4)}
 const d=ex.prefix(w);d.tr[w.length]=Array(5).fill(w.length+1);
 for(const q of loops)d.tr[q][3]=q;return d;
}
function certify(lo,hi,rangeDepth=20,maxDepth=8){
 const A=ex.build("0RE"),R=ex.range(A,rangeDepth);
 const cells=cert.cells.filter(c=>c.kind==="halt"&&c.xs.some(x=>x[1])&&c.xs[0][0]>=lo&&c.xs[0][0]<=hi);
 let U=ex.prefix([1]);U.acc.fill(false);for(const c of cells)U=ex.union(U,target(c));
 let D=ex.inter(U,R);const log=[];
 for(let i=0;i<=maxDepth;i++){
  const m=ex.boundM(D),root=ex.accepts(D,[2,0,2]);
  log.push({i,m,n:D.tr.length,root});
  if(root)return {lo,hi,count:cells.length,ok:false,log};
  if(ex.empty(D))return {lo,hi,count:cells.length,ok:true,log};
  if(m===null||i===maxDepth)return {lo,hi,count:cells.length,ok:false,log};
  D=ex.previousEven(A,D,R);
 }
}
if(require.main===module)console.log(JSON.stringify(certify(Number(process.argv[2]??0),Number(process.argv[3]??24)),null,2));
module.exports={target,certify};
