"use strict";
const {K,T,END,INIT,apply,runD,checkD}=require("./strict-transducer.js");
const {minimize}=require("./ice-learner.js");
function imageD(D,limit=20000){
 let n=D.tr.length,co=D.acc.map(Boolean),changed=true;while(changed){changed=false;for(let i=0;i<n;i++)if(!co[i]&&D.tr[i].some(j=>co[j])){co[i]=true;changed=true}}
 const E=[],O=[],newN=()=>{E.push([]);O.push(Array.from({length:K},()=>[]));return E.length-1},s=newN(),f=newN();
 function edge(a,w,b){if(!w.length){E[a].push(b);return}for(let i=0;i<w.length;i++){let c=i===w.length-1?b:newN();O[a][Number(w[i])].push(c);a=c}}
 const prod=new Map,Q=[],id=(a,t)=>{let k=a*14+t;if(!prod.has(k)){prod.set(k,newN());Q.push([a,t])}return prod.get(k)};
 for(let [t,o] of INIT)edge(s,o,id(0,t));
 for(let j=0;j<Q.length;j++){
  const [a,t]=Q[j],x=id(a,t),e=END[t];
  if(D.acc[a]&&e&&!e.bad)edge(x,e.out,f);
  for(let g=0;g<K;g++){let z=T[t][g],b=D.tr[a][g];if(z&&z[0]!==13&&co[b])edge(x,z[1],id(b,z[0]))}
 }
 // backward prune dead NFA nodes before subset construction
 const R=Array.from({length:E.length},()=>[]);for(let i=0;i<E.length;i++){for(let j of E[i])R[j].push(i);for(let xs of O[i])for(let j of xs)R[j].push(i)}
 const live=new Uint8Array(E.length),stack=[f];live[f]=1;for(let j=0;j<stack.length;j++)for(let i of R[stack[j]])if(!live[i]){live[i]=1;stack.push(i)}
 let mark=new Uint32Array(E.length),stamp=0;
 function closure(xs){stamp++;let a=[];for(let i of xs)if(live[i]&&mark[i]!==stamp){mark[i]=stamp;a.push(i)}for(let j=0;j<a.length;j++)for(let i of E[a[j]])if(live[i]&&mark[i]!==stamp){mark[i]=stamp;a.push(i)}return a.sort((a,b)=>a-b)}
 let ds=[],M=new Map(),tr=[],acc=[];const add=a=>{let k=a.join(",");if(!M.has(k)){M.set(k,ds.length);ds.push(a)}return M.get(k)};add(closure([s]));
 for(let i=0;i<ds.length;i++){if(ds.length>limit)return {ok:false,nfa:E.length,det:ds.length};let a=ds[i];acc.push(a.includes(f));let row=[];for(let g=0;g<K;g++){let xs=[];for(let j of a)xs.push(...O[j][g]);row.push(add(closure(xs)))}tr.push(row)}
 return {ok:true,D:minimize({tr,acc}),nfa:E.length,det:ds.length};
}
function intersect(A,B){
 let Q=[],M=new Map(),id=(a,b)=>{let k=a*B.tr.length+b;if(!M.has(k)){M.set(k,Q.length);Q.push([a,b])}return M.get(k)},tr=[],acc=[];id(0,0);
 for(let i=0;i<Q.length;i++){let [a,b]=Q[i];acc.push(A.acc[a]&&B.acc[b]);tr.push(Array.from({length:K},(_,g)=>id(A.tr[a][g],B.tr[b][g])))}
 return minimize({tr,acc});
}
module.exports={imageD,intersect};
