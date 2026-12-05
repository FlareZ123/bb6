"use strict";
// Coefficients [constant,m-parameter,x-parameter,y-parameter].
const A=(c,d=0,e=0,f=0)=>[c,d,e,f],add=(a,b)=>a.map((v,i)=>v+b[i]),mul=(a,n)=>a.map(v=>v*n),sub=(a,n)=>add(a,A(-n));
function pos(a){if(a.some(v=>!Number.isSafeInteger(v)||v<0))throw Error("negative/unsafe "+a);if(!a[0]){let i=a.slice(1).findIndex(v=>v>0);if(i>=0)throw {split:i,kind:"zero"}}return a[0]>0}
function parity(a){let i=a.slice(1).findIndex(v=>v%2);if(i>=0)throw {split:i,kind:"parity"};return a[0]%2}
function half(a){parity(a);return [Math.floor(a[0]/2),...a.slice(1).map(v=>v/2)]}
function push(O,g,n=A(1)){if(!pos(n))return;let z=O.at(-1);if(z&&z[0]===g)z[1]=add(z[1],n);else O.push([g,n])}
function join(...Ps){let O=[];for(let P of Ps)for(let [g,n] of P)push(O,g,n);return O}
// A prefix describes P(t)W for arbitrary finite natural gap suffix W, t>=0.
// Returns only the known prefix of the output. Boundary = an input symbol
// or the absence of one would have to be determined from W.
function step(P){
 let i=0,rem=P[0]?.[1]||A(0),V=[],vl=A(0),c=A(0),a,delta=0,pre=[];
 const peek=()=>P[i]?.[0],pop=()=>{let g=peek();if(g!==undefined){rem=sub(rem,1);if(!pos(rem)){i++;rem=P[i]?.[1]||A(0)}}return g},
 run=()=>{let n=rem;if(pos(n)){i++;rem=P[i]?.[1]||A(0)}return n},
 v=(g,n=A(1))=>{push(V,g,n);vl=add(vl,n)},cost=n=>{c=add(c,Array.isArray(n)?n:A(n))};
 v(1);
 while(true){
  let g=peek();if(g===undefined)return {kind:"boundary"};
  if(g===3){let n=run();v(1,mul(n,2));cost(mul(n,4));continue}
  g=pop();
  if(g===2){
   let k=A(0);if(peek()===1){k=run();v(1,k)}
   let t=peek();if(t===undefined)return {kind:"boundary"};
   if(t===0){pop();v(1);v(2);cost(add(A(9),mul(k,4)));if(peek()===undefined)return {kind:"boundary"};if(peek()===0){pop();continue}delta=-1;a=1;break}
   v(1,A(3));cost(add(A(8),mul(k,4)));if(t===2){pop();continue}if(t<3)throw Error("bad t");delta=-3;a=1;break
  }
  if(g===0){a=2;cost(3);break}
  if(g>=4){pre.push(g-4);v(1,A(2));a=1;cost(4);break}
  if(g!==1)throw Error("bad gap");let t=peek();if(t===undefined)return {kind:"boundary"};cost(3);return {kind:t===0?"halt":"gate",t,c}
 }
 let O=[],pending=0;
 const even=parity(vl)===0;if(even){push(O,2);push(O,0);cost(18)}else cost(6);
 const pair=(b,d)=>{if(b===1){push(O,d+2);cost(d+5)}else{push(O,2);push(O,d);cost(d+14)}};
 for(let j=0;j<V.length;j++){
  const [g,nn]=V[j];let n=sub(nn,even&&j===0?1:0);
  if(pending&&pos(n)){pair(pending,g);pending=0;n=sub(n,1)}
  let pairs=half(n);if(pos(pairs)){if(g===1){push(O,3,pairs);cost(mul(pairs,6))}else{push(O,2,mul(pairs,2));cost(mul(pairs,16))}}
  if(parity(n))pending=g;
 }
 if(!pending)throw Error("decoder parity");
 if(pending===1){push(O,a+1);cost(a+4)}else{push(O,2);push(O,a-1);cost(a+13)}
 for(let g of pre)push(O,g);
 if(delta){if(peek()===undefined)return {kind:"boundary"};push(O,pop()+delta)}
 if(i<P.length){push(O,P[i][0],rem);for(let j=i+1;j<P.length;j++)push(O,...P[j])}
 return {kind:even?"even":"odd",G:O,c}
}
function word(s){let O=[];for(let g of s)push(O,g);return O}
function trace(P,max=1000){let c=A(0),even=0,states=[];for(let r=0;r<max;r++){let q=step(P);states.push(P);if(!q.G)return {kind:q.kind,r,even,t:q.t,c:q.c?add(c,q.c):c,P,states};if(q.kind==="even")even++;P=q.G;c=add(c,q.c)}return {kind:"limit",P,states,c,even}}

const inSet=(v,...a)=>a.includes(v);
function expectedHalt(m,x,y){
 switch(x){
 case 0:return m===14&&y===1;
 case 2:return m===12||m===28&&y===3;
 case 3:return m===29&&y===4;
 case 4:return m===21;
 case 6:return m===30||m===44&&y===4;
 case 8:return m===39||inSet(m,43,44)&&y>=1||m===52&&y===3;
 case 10:return inSet(m,48,52,53)&&y===0;
 case 11:return m===0&&y===2||m===57&&y>=2||m===64&&y===3;
 case 12:return m>=65&&y===2||m===65&&y===4;
 case 13:return y===2&&(inSet(m,2,11,20,29,38,47,56,65,17,26,35,44,53,62,68,69))||m===66&&y>=2||m===15&&y===3||m===69&&y===4;
 case 14:return y===2&&inSet(m,21,30,39,48,57,66,24,33,42,51,60,69);
 case 15:return m===75&&y>=2||inSet(m,79,80)&&y===2;
 case 17:return inSet(m,84,88,89)&&y>=3;
 default:return false;
 }
}
// Truth of expectedHalt is constant beyond these caps in each coordinate.
// A ray needs every member below the cap plus one member at/above it.
function samples([b,k],cap){
 if(!k)return [b];
 const v=[];while(b<cap){v.push(b);b+=k}v.push(b);return v;
}
function classifyThree(){
 const counts={boundary:0,gate:0,halt:0},halts=[],leaves=[],queue=[],gates={};
 let max=0,splits=0;
 // Each axis [b,k] means b+k*N (N>=0); k=0 is singleton.
 // The seed cells partition all N^3 disjointly.
 for(let x=0;x<=19;x++)for(let m=0;m<=90;m++)queue.push([[m,m===90?1:0],[x,x===19?1:0],[0,1]]);
 while(queue.length){
   if(splits>20000)throw Error("unclosed partition");
   const d=queue.pop(),a=i=>{const v=A(d[i][0]);v[i+1]=d[i][1];return v};
   try{
     const q=trace(join(word([2,0]),[[3,a(0)]],word([4]),[[3,a(1)]],word([4]),[[3,a(2)]],word([4])),1200);
     if(!Object.hasOwn(counts,q.kind))throw Error("unclosed cell: "+JSON.stringify(d));
     counts[q.kind]++;max=Math.max(max,q.r);
     const leaf={d,kind:q.kind,r:q.r,even:q.even,c:q.c,P:q.P};
     if(q.kind==="gate"){leaf.t=q.t;gates[q.t]=(gates[q.t]||0)+1}
     if(q.kind==="halt")halts.push(leaf);
     for(const m of samples(d[0],90))for(const x of samples(d[1],19))for(const y of samples(d[2],5))
       if(expectedHalt(m,x,y)!==(q.kind==="halt"))throw Error("table mismatch "+JSON.stringify({d,m,x,y,kind:q.kind}));
     leaves.push(leaf);
   }catch(e){
     if(e.split===undefined)throw e;
     const i=e.split,[b,k]=d[i],u=d.map(v=>v.slice()),v=d.map(v=>v.slice());
     if(!k)throw Error("cannot split singleton");
     // Zero vs positive parameter, or even vs odd parameter.
     if(e.kind==="zero"){u[i]=[b,0];v[i]=[b+k,k]}
     else if(e.kind==="parity"){u[i]=[b,2*k];v[i]=[b+k,2*k]}
     else throw Error("unknown split");
     queue.push(v,u);splits++;
   }
 }
 if(leaves.length!==1820+splits)throw Error("partition size");
 return {counts,max,splits,gates,halts,leaves};
}
module.exports={classifyThree,expectedHalt,step,trace,A,join,word};
if(typeof require!=="undefined"&&require.main===module){
 const q=classifyThree();
 if(!process.argv.includes("--all"))delete q.leaves;
 console.log(JSON.stringify(q,null,2));
}
