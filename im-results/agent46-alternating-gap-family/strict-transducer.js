"use strict";
// Exact canonical transducer for 0RE and 1LB, restricted to gaps 0..4 and F0 next gap 3.
// State 0..11: scan/after2/after20/gate, each with pending V digit 0/1/2.
// 12: copy; 13: unsafe gate. Two initial parity branches.
const K=5,COPY=12,BAD=13;
function append(p,digits){let out="";for(let d of digits){if(!p)p=d;else{out+=p===1?String(d+2):"2"+d;p=0}}return [p,out]}
function finish(p,a){return p===1?String(a+1):p===2?"2"+(a-1):null}
function action(t,g){
 if(t===COPY)return [COPY,String(g)];if(t===BAD)return [BAD,""];
 const k=Math.floor(t/3),p=t%3;
 const emit=(q,d=[])=>{const [r,o]=append(p,d);return [3*q+r,o]};
 const exit=(a,d=[],tail="")=>{const [r,o]=append(p,d),f=finish(r,a);return f===null?null:[COPY,o+f+tail]};
 if(k===0){
  if(g===3)return emit(0,[1,1]);
  if(g===2)return emit(1);
  if(g===0)return exit(2);
  if(g===4)return exit(1,[1,1],"0");
  if(g===1)return emit(3);
 }
 if(k===1){
  if(g===1)return emit(1,[1]);
  if(g===0)return emit(2,[1,2]);
  if(g===2)return emit(0,[1,1,1]);
  if(g>=3)return exit(1,[1,1,1],String(g-3));
 }
 if(k===2){
  if(g===0)return emit(0);
  return exit(1,[],String(g-1));
 }
 if(k===3){
  if(g!==3)return [BAD,""];
  return exit(2,[1],"2");
 }
 throw Error("bad transducer action");
}
function end(t){
 if(t===COPY)return {out:""};if(t===BAD||Math.floor(t/3)===3)return {bad:true};
 const k=Math.floor(t/3),p=t%3,[r,o]=append(p,k===0?[1,1]:k===1?[1,1,1]:[]),f=finish(r,1);
 return f===null?null:{out:o+f};
}
const INIT=[[1,""],[0,"20"]];
const T=Array.from({length:14},(_,t)=>Array.from({length:K},(_,g)=>action(t,g))),END=Array.from({length:14},(_,t)=>end(t));
function apply(w){
 let res=[];
 for(let [t,o] of INIT){for(let ch of w){const q=T[t][Number(ch)];if(!q){t=-1;break}t=q[0];o+=q[1]}
  if(t<0)continue;const e=END[t];if(!e)continue;if(e.bad)return {bad:true};res.push(o+e.out);
 }
 if(res.length!==1)throw Error("nonunique good output "+w+" "+JSON.stringify(res));
 return {out:res[0]};
}
function runD(D,w,s=0){for(let ch of w)s=D.tr[s][Number(ch)];return s}
// Find counterexamples to inductivity or strict safety. All input paths are
// explored in the product of two copies of D with the 14-state transducer.
function checkD(D,limit=1){
 const n=D.tr.length,seen=new Map(),Q=[],out=[];
 const enc=(a,t,b)=>(a*14+t)*n+b;
 const push=(a,t,b,prev=-1,g=-1)=>{const k=enc(a,t,b);if(!seen.has(k)){seen.set(k,Q.length);Q.push({a,t,b,prev,g})}};
 for(let [t,o] of INIT)push(0,t,runD(D,o));
 function word(j){let w="";while(Q[j].prev>=0){w=Q[j].g+w;j=Q[j].prev}return w}
 // Ignore input states that cannot lead to acceptance.
 let co=D.acc.map(Boolean),changed=true;while(changed){changed=false;for(let i=0;i<n;i++)if(!co[i]&&D.tr[i].some(j=>co[j])){co[i]=true;changed=true}}
 for(let j=0;j<Q.length;j++){
  const {a,t,b}=Q[j];if(!co[a])continue;
  const e=END[t];
  if(D.acc[a]&&e&&(e.bad||!D.acc[runD(D,e.out,b)])){
   const x=word(j),q=apply(x);
   if(q.bad)out.push({x,bad:true});else{if(D.acc[runD(D,q.out)])throw Error("spurious implication");out.push({x,y:q.out})}
   if(out.length>=limit)return {ok:false,ces:out,states:Q.length};
  }
  for(let g=0;g<K;g++){const z=T[t][g],a2=D.tr[a][g];if(z&&co[a2])push(a2,z[0],runD(D,z[1],b),j,g)}
 }
 return {ok:!out.length,ces:out,states:Q.length};
}
module.exports={K,T,END,INIT,apply,runD,checkD};
