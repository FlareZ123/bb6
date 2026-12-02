"use strict";
const A=(c,d=0)=>[c,d],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],mul=(a,n)=>[a[0]*n,a[1]*n],sub=(a,n)=>add(a,A(-n));
function pos(a){if(a[0]<0||a[1]<0||(!a[0]&&a[1]))throw Error("split: positivity "+a);return a[0]>0}
function parity(a){if(a[1]%2)throw Error("split: parity "+a);return a[0]%2}
function half(a){parity(a);return [Math.floor(a[0]/2),a[1]/2]}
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
function certify(){
 const check=(p,msg)=>{if(!p)throw Error(msg)},cases=[];
 for(let x=0;x<=6;x++){
  let b=x===6?1:0,row=[];
  for(let m=0;m<=17;m++){
   let q=trace(join(word([2,0]),[[3,A(m)]],word([4]),[[3,A(x,b)]],word([4])));
   check(["boundary","gate","halt"].includes(q.kind),"unfinished");
   check((q.kind==="halt")===(m===12&&x===2),"unexpected halt classification");
   if(q.kind==="halt")check(q.r===35&&q.c[0]===8938&&q.c[1]===0&&q.even===0,"halt cost");
   row.push(q.kind==="boundary"?"B"+q.r:q.kind==="gate"?"G"+q.t+"/"+q.r:"H"+q.r);
  }
  cases.push(row);
 }
 const bounds=[];
 for(let x=0;x<=4;x++){
  let q=trace(join(word([4]),[[3,A(x,x===4?1:0)]],word([4])));
  check(q.kind==="boundary"&&q.even===0,"inner trace");
  let D=Math.max(...q.states.map((P,j)=>3*j+1-(P[0]?.[0]===3?P[0][1][0]:0)));
  check(D<=18,"outer lift threshold "+x+":"+D);
  bounds.push({x,odd:q.r,D});
 }
 const steps=[4,6,8,10,14,16,19,18,18],collision=[];
 for(let a=0;a<9;a++){
  let P=word([2,0,...Array(a).fill(3),2,0,3,3]),c=A(0),even=0;
  for(let j=0;j<steps[a];j++){let q=step(P);check(q.G,"collision crossed boundary");if(q.kind==="even")even++;c=add(c,q.c);P=q.G}
  collision.push({a,n:steps[a],P:P.map(([g,k])=>String(g).repeat(k[0])).join(""),c:c[0],even});
 }
 return {cases,bounds,collision};
}
module.exports={A,add,mul,sub,join,step,word,trace,certify};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(certify(),null,2));
