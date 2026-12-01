"use strict";
// Exact unary interior transducer, with nondeterministic reset choice only.
function bitModel(){
 const Z=4,O=5,E=3,S=2;const rep=(x,n)=>Array(n).fill(x);
 const key=s=>s.z?String(s.z):[s.stage,s.m,s.p,s.h,s.g??"",s.left??"",s.base??"",s.kind??"",s.odd??""].join(",");
 const init=m=>[0,1].map(p=>({stage:"init",m,p,h:1,z:0}));
 function addOnes(a,n){if(a.s.h>=0)a.s={...a.s,h:(a.s.h+n)%2};else a.e.push(...rep(O,n));return a}
 function closeHead(a){if(a.s.h>=0){a.e.push(a.s.h);a.s={...a.s,h:-1}}return a}
 function beginB(a,n){addOnes(a,3);closeHead(a);a.e.push(...rep(Z,n-2));return a}
 function atom2(a,p){if(p===0)addOnes(a,2);else addOnes(a,4);return a}
 const bad=(reason,s,t)=>({bad:{reason,stage:s.stage,m:s.m,p:s.p,g:s.g,t},out:[]});
 const result=a=>({out:[a]});
 function turn(a,kind,t){
   let s=a.s,expected=kind==="F1"||s.m===0?0:1;
   if(1-s.p!==expected)return {out:[]};
   if(kind==="F1"){addOnes(a,3);closeHead(a);a.e.push(Z,O);a.s={z:1};return result(a)}
   if(s.m===0)addOnes(a,1);
   addOnes(a,s.m===0?6:5);
   if(kind==="blank"){closeHead(a);a.e.push(E);a.s={z:2};return result(a)}
   a.s=a.s.h>=0?{stage:"headTail",h:a.s.h,z:0}:{z:1};return result(a)
 }
 function beginPrimary(a){
  let s=a.s,p=s.p,base=s.base,kind;
  if(p===0){addOnes(a,base);kind="A"}
  else if(base===2)kind="Bpending";
  else{beginB(a,base);kind="Bpositive"}
  a.s={stage:"pairs",m:s.m,p:1-p,h:a.s.h,kind,odd:0,z:0};return result(a)
 }
 function stepInternal(a,t){
  let s=a.s;
  if(s.z===1){a.e.push(t);a.s={z:t===E?2:1};return result(a)}
  if(s.z===2)return {out:[]};
  if(s.stage==="init"){
   let out=[],p=s.p;
   if(p===0){a.s={stage:"gap",m:s.m,p:1,h:1,g:0,z:0};return stepInternal(a,t)}
   for(let r of [1,3]){let b={s:{stage:"gap",m:s.m,p:0,h:-1,g:0,z:0},e:[...a.e,0,...rep(Z,r),O]};let q=stepInternal(b,t);if(q.bad)return q;out.push(...q.out)}return {out}
  }
  if(s.stage==="headTail"){
   if(t===O){a.s={...s,h:1-s.h};return result(a)}
   if(t===Z||t===E){closeHead(a);a.e.push(t);a.s={z:t===E?2:1};return result(a)}
   return bad("malformed head tail",s,t)
  }
  if(s.stage==="gap"){
   if(t===Z){if(s.g===3)return turn(a,"wide",t);a.s={...s,g:s.g+1};return result(a)}
   if(t===E){if(s.g!==0)return bad("trailing zero gap",s,t);return turn(a,"blank",t)}
   if(t!==O||s.g===0)return bad("malformed gap",s,t);
   let g=s.g,m=s.m;
   if(m===1&&g===1){a.s={stage:"F1check",m,p:s.p,h:s.h,z:0};return result(a)}
   let need=m?(g===2?4:2):(g===1?3:g===2?4:2),base=m?(g===2?5:4):(g===1?4:g===2?3:2);
   if(!m&&g!==1){atom2(a,s.p);a.s={...a.s,p:1-s.p}}
   a.s={stage:"need",m,p:a.s.p,h:a.s.h,left:need-1,base,z:0};return result(a)
  }
  if(s.stage==="F1check"){if(t!==O)return bad("F1 singleton",s,t);return turn(a,"F1",t)}
  if(s.stage==="need"){
   if(t!==O)return bad("short crossing",s,t);
   if(s.left===1)return beginPrimary(a);
   a.s={...s,left:s.left-1};return result(a)
  }
  if(s.stage==="pairs"){
   if(t===O){
    if(s.odd===0){a.s={...s,odd:1};return result(a)}
    if(s.kind==="A")addOnes(a,2);
    else if(s.kind==="Bpending"){beginB(a,4);a.s={...a.s,kind:"Bpositive"}}
    else a.e.push(Z,Z);
    a.s={...a.s,odd:0};return result(a)
   }
   if(t!==Z&&t!==E)return bad("malformed unary run",s,t);
   if(s.kind==="Bpending")addOnes(a,4);else if(s.kind==="Bpositive")a.e.push(O);
   a.s={stage:"gap",m:1-s.odd,p:s.p,h:a.s.h,g:0,z:0};return stepInternal(a,t)
  }
  throw Error("unknown stage "+s.stage)
 }
 const step=(s,t)=>stepInternal({s:{...s},e:[]},t);
 function word(w){let o=[Number(w[0]%2)];for(let j=1;j<w.length;j+=2)o.push(...rep(Z,w[j]),...rep(O,w[j+1]));o.push(E);return o}
 function outputs(w){let z=init(w[0]).map(s=>({s,e:[]})),bad=null;for(let i=1;i<w.length;i++){let nz=[];for(let a of z){let r=step(a.s,w[i]);if(r.bad)bad=r.bad;for(let b of r.out)nz.push({s:b.s,e:[...a.e,...b.e]})}z=nz}return {bad,words:[...new Set(z.filter(a=>a.s.z===2).map(a=>a.e.join(",")))]}}
 return {K:"exact-unary",M:0,S,E,BASE:6,key,init,step,word,outputs,decode:t=>t===Z?"0":t===O?"1":String(t)}
}

function testBits(model,concrete,N=5000){
 let seed=123456789,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n},safe=0,bad=0;
 for(let i=0;i<N;i++){let w=[20+rand(100)];for(let j=rand(7);j>0;j--)w.push(1+rand(18),1+rand(24));let v=concrete(w),r=model.outputs(model.word(w));if(v===null){if(!r.bad)throw Error("missed unsafe "+w);bad++}else{if(!r.words.includes(model.word(v).join(",")))throw Error("missed output "+w+" -> "+v+" "+JSON.stringify(r));safe++}}
 return {safe,bad}
}
module.exports={bitModel,testBits};
if(require.main===module){const {concrete}=require("./abstract_regular.cjs");console.log(testBits(bitModel(),concrete,5000))}
