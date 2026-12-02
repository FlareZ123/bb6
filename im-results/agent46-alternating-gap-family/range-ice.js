"use strict";
const {K,T,END,INIT,apply,runD,checkD}=require("./strict-transducer.js");
const {minimize,learn,initial}=require("./ice-learner.js");
const {imageD,intersect}=require("./forward-range.js");
function preBad(D,limit=100000){
 let n=D.tr.length,Q=[],M=new Map(),tr=[],acc=[];
 const branch=(t,b)=>t*n+b,init=INIT.map(([t,o])=>branch(t,runD(D,o)));
 const id=(a,b)=>{if(a>=12*n&&a<13*n&&b>=0&&b<12*n)throw Error("unexpected two live parity exits");if(a===-2||b===-2){a=-2;b=-2}let k=a+":"+b;if(!M.has(k)){M.set(k,Q.length);Q.push([a,b])}return M.get(k)};
 const next=(a,g)=>{if(a<0)return a;let t=Math.floor(a/n),b=a%n,z=T[t][g];return !z?-1:z[0]===13?-2:branch(z[0],runD(D,z[1],b))};
 const fin=a=>{if(a===-2)return true;if(a<0)return false;let e=END[Math.floor(a/n)];return !!e&&(e.bad||D.acc[runD(D,e.out,a%n)])};
 id(...init);
 for(let i=0;i<Q.length;i++){if(Q.length>limit)return {ok:false,states:Q.length};let [a,b]=Q[i];acc.push(fin(a)||fin(b));tr.push(Array.from({length:K},(_,g)=>id(next(a,g),next(b,g))))}
 return {ok:true,D:minimize({tr,acc}),raw:Q.length};
}
function intersectionWords(A,B,limit=30){
 let Q=[],M=new Map(),out=[],id=(a,b,j,g)=>{let k=a*B.tr.length+b;if(!M.has(k)){M.set(k,Q.length);Q.push([a,b,j,g])}};
 id(0,0,-1,-1);const word=i=>{let w="";while(Q[i][2]>=0){w=Q[i][3]+w;i=Q[i][2]}return w};
 for(let i=0;i<Q.length;i++){let [a,b]=Q[i];if(A.acc[a]&&B.acc[b]){out.push(word(i));if(out.length>=limit)break}for(let g=0;g<K;g++)id(A.tr[a][g],B.tr[b][g],i,g)}
 return out;
}
function reverseD(D,limit=20000){
 let n=D.tr.length,R=Array.from({length:n},()=>Array.from({length:K},()=>[]));for(let i=0;i<n;i++)for(let g=0;g<K;g++)R[D.tr[i][g]][g].push(i);
 let Q=[],M=new Map(),tr=[],acc=[],id=xs=>{let a=[...new Set(xs)].sort((a,b)=>a-b),k=a.join(",");if(!M.has(k)){M.set(k,Q.length);Q.push(a)}return M.get(k)};
 id(D.acc.flatMap((x,i)=>x?[i]:[]));
 for(let i=0;i<Q.length;i++){if(Q.length>limit)return null;let a=Q[i];acc.push(a.includes(0));tr.push(Array.from({length:K},(_,g)=>id(a.flatMap(j=>R[j][g]))))}
 return minimize({tr,acc})
}
const rev=w=>w.split("").reverse().join("");
function reverseData(data){return {pos:data.pos.map(rev),neg:data.neg.map(rev),imp:data.imp.map(([x,y])=>[rev(x),rev(y)])}}
function enrichNegative(w,depth=200,maxLen=5000){let a=[];for(let i=0;i<depth&&w.length<=maxLen;i++){a.push(w);let q=apply(w);if(q.bad)return a;w=q.out}return null}
function runRange(data,domain,bad,opts={}){
 let start=Date.now(),out=[],seenN=new Set(data.neg),seenI=new Set(data.imp.map(x=>x.join(":"))),D,last;
 const addN=x=>{if(seenN.has(x))return false;seenN.add(x);data.neg.push(x);return true};
 const addI=(x,y)=>{let k=x+":"+y;if(seenI.has(k))return false;seenI.add(k);data.imp.push([x,y]);return true};
 for(let i=0;i<(opts.rounds||100);i++){
  let r=learn(opts.reverse?reverseData(data):data,opts),d=opts.reverse?reverseD(r.D):r.D;
  if(!d)return {ok:false,reason:"reverse determinization limit",data,out};
  D=domain?intersect(d,domain):d;
  let negs=bad?intersectionWords(D,bad,opts.batch||20):[],ces=[],source=negs.length?"backward":"inductive";
  if(negs.length)ces=negs.map(x=>({x,bad:true}));else{last=checkD(D,opts.batch||20);ces=last.ces;if(last.ok){out.push({i,states:D.tr.length,pt:r.stats.N,neg:data.neg.length,imp:data.imp.length,ok:true});return {ok:true,D,data,out}}}
  out.push({i,states:D.tr.length,raw:r.D.tr.length,pt:r.stats.N,neg:data.neg.length,imp:data.imp.length,source,ce:ces.slice(0,2)});
  let change=false;
  for(let c of ces){
   if(c.bad){change=addN(c.x)||change;continue}
   let neg=opts.enrich?enrichNegative(c.x,opts.enrich):null;
   if(neg){change=addN(c.x)||change;for(let j=1;j<neg.length;j++)if(j===neg.length-1||j%10===0)change=addN(neg[j])||change}
   else change=addI(c.x,c.y)||change;
  }
  if(!change)throw Error("known constraint counterexample");
  if(Date.now()-start>(opts.ms||10000))break;
 }
 return {ok:false,D,data,out};
}
module.exports={preBad,intersectionWords,reverseD,reverseData,runRange,enrichNegative};
