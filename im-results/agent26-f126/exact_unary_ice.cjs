"use strict";
const {bitModel}=require("./exact_unary_transducer.cjs");
function learnInvariant(m,opts={}){
 const Z=4,O=5,E=m.E,min=opts.min??4,rounds=opts.rounds??500,teacherCap=opts.teacherCap??200000,seedSteps=opts.seedSteps??40,seedRuns=opts.seedRuns??3,mergeMode=opts.mergeMode??1;
 const P=new Map,N=new Map,I=new Map,root=m.word([20,1,14]);
 const wk=w=>w.join(","),put=(map,w)=>map.set(wk(w),w);
 put(P,root);
 // A fixed regular guard: canonical words and every interior one-run >= min.
 function gstep(g,t){if(g===0)return t===0||t===1?1:-1;if(g===1)return t===Z?2:t===E?min+3:-1;if(g===2)return t===Z?2:t===O?3:-1;if(g>=3&&g<=min+2){if(t===O)return Math.min(min+2,g+1);if(g===min+2)return t===Z?2:t===E?min+3:-1;return -1}return -1}
 function gok(w){let g=0;for(let t of w){g=gstep(g,t);if(g<0)return false}return g===min+3}
 function exactNondet(w){
  let y=w[0]===0?20:21,mode=w[0],buf=[mode?y:y-1],j=1,phase,out;
  while(true){let g=j>=w.length?null:w[j],x=w[j+1];
   if(g===null||g>=4){let base=mode?5:6;out=g===null?[base]:g===4?[base+x,...w.slice(j+2)]:[base,g-4,x,...w.slice(j+2)];phase=mode?1:0;if(!mode)buf[buf.length-1]++;break}
   if(mode&&g===1){if(x<2)return null;out=[3,1,x-1,...w.slice(j+2)];phase=0;break}
   let need=mode?(g===2?4:2):(g===1?3:g===2?4:2);if(x<need)return null;
   let odd=(x-need)%2,base=mode?(g===2?5:4):(g===1?4:g===2?3:2);if(!mode&&g!==1)buf.push(2);buf.push(base+x-need-odd);mode=1-odd;j+=2
  }
  for(let k=buf.length-1;k>=0;k--){let n=buf[k];if(!phase)out[0]+=n;else if(n===2)out[0]+=4;else{out[0]++;out=[3,n-2,...out]}phase=1-phase}
  return out[0]===3?[[0,1,...out.slice(2)],[0,3,...out.slice(2)]]:[[out[0]%2,...out.slice(1)]]
 }
 let seed=123456789,R=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
 for(let a=0;a<seedRuns;a++){let w=[0,1,14];for(let j=0;j<seedSteps;j++){let v=exactNondet(w);if(!v)return {error:"real nondet failure",w};w=v[R()%v.length];let bits=m.word(w);if(!gok(bits))return {error:"real nondet guard failure",w};put(P,bits)}}
 // State type is a prefix structural signature, used only to restrict greedy merges.
 function typ(prev,t){
  if(t===0||t===1)return {kind:"H",n:0,depth:0,h:t,g:0};
  if(t===E)return {kind:"E",n:0,depth:0,h:0,g:0};
  let kind=t===Z?"Z":"O",n=prev.kind===kind?prev.n+1:1,depth=prev.kind==="H"?1:prev.kind==="O"&&kind==="Z"?prev.depth+1:prev.depth;
  return {kind,n,depth,h:prev.h,g:kind==="O"&&prev.kind==="Z"?prev.n:prev.g}
 }
 function type(a){
  if(mergeMode===0)return a.kind;
  if(a.kind==="H"||a.kind==="E"||a.kind==="S")return a.kind+(mergeMode>=3&&a.kind==="H"?a.h:"");
  let cap=a.kind==="Z"?4:6,n=a.n<=cap?a.n:"L"+(a.n%2);
  if(mergeMode===1)return a.kind+n;
  if(mergeMode===2)return a.kind+n+":"+(a.depth===1?1:2);
  return a.kind+n+":"+(a.depth===1?1:2)+":"+(a.kind==="O"?Math.min(a.g,4):"")+":"+(a.depth===1?a.h:"")
 }
 function build(){
  let nodes=[{t:new Map,typ:{kind:"S",n:0,depth:0,h:0,g:0}}],ends=new Map;
  function insert(w){let i=0;for(let t of w){let j=nodes[i].t.get(t);if(j===undefined){j=nodes.length;nodes[i].t.set(t,j);nodes.push({t:new Map,typ:typ(nodes[i].typ,t)})}i=j}ends.set(wk(w),i);return i}
  for(let w of P.values())insert(w);for(let w of N.values())insert(w);for(let [a,b] of I.values()){insert(a);insert(b)}
  let pos=[...P.keys()].map(k=>ends.get(k)),neg=[...N.keys()].map(k=>ends.get(k)),imp=[...I.values()].map(([a,b])=>[ends.get(wk(a)),ends.get(wk(b))]);
  let par=nodes.map((_,i)=>i),types=nodes.map(x=>type(x.typ)),find=x=>{while(par[x]!==x)x=par[x];return x};
  function labels(){
   let a=new Set(pos.map(find)),b=new Set(neg.map(find)),adj=new Map;
   for(let x of a)if(b.has(x))return null;
   for(let [i,j] of imp){let x=find(i),y=find(j);if(!adj.has(x))adj.set(x,[]);adj.get(x).push(y)}
   let q=[...a];for(let k=0;k<q.length;k++)for(let y of adj.get(q[k])||[])if(!a.has(y)){if(b.has(y))return null;a.add(y);q.push(y)}
   return a
  }
  if(!labels())return {error:"inconsistent samples",nodes:nodes.length};
  function merge(a,b){
   let q=[[a,b]],undo=[];
   function rollback(){for(let i=undo.length-1;i>=0;i--){let [k,x,y]=undo[i];if(k===0)par[x]=x;else nodes[x].t.delete(y)}}
   for(let k=0;k<q.length;k++){
    let x=find(q[k][0]),y=find(q[k][1]);if(x===y)continue;if(types[x]!==types[y]){rollback();return false}
    par[y]=x;undo.push([0,y]);for(let [t,j] of nodes[y].t){let h=nodes[x].t.get(t);if(h===undefined){nodes[x].t.set(t,j);undo.push([1,x,t])}else q.push([h,j])}
   }
   if(!labels()){rollback();return false}return true
  }
  let red=new Set([0]),merges=0,promotes=0;
  while(true){
   red=new Set([...red].map(find));let blue=new Set;
   for(let i of red)for(let j of nodes[i].t.values()){let k=find(j);if(!red.has(k))blue.add(k)}
   if(!blue.size)break;let b=Math.min(...blue),ok=false;
   for(let a of red)if(types[a]===types[b]&&merge(a,b)){ok=true;merges++;break}
   if(!ok){red.add(b);promotes++}
  }
  let acc=labels(),q=[],ix=new Map(),d=[];
  // Intersect the learned quotient with the guard before using it as a candidate.
  function get(i,g){i=find(i);let k=i+"/"+g,j=ix.get(k);if(j===undefined){j=q.length;ix.set(k,j);q.push({i,g})}return j}
  get(0,0);
  for(let k=0;k<q.length;k++){let {i,g}=q[k],t=new Map;for(let [a,j] of nodes[i].t){let h=gstep(g,a);if(h>=0)t.set(a,get(j,h))}d.push({accept:acc.has(i)&&g===min+3,t})}
  // Trim dead states. Teacher needs every retained transition extend to acceptance.
  let rev=d.map(()=>[]),live=new Set,stack=[];
  for(let i=0;i<d.length;i++){if(d[i].accept){live.add(i);stack.push(i)}for(let j of d[i].t.values())rev[j].push(i)}
  for(let i=0;i<stack.length;i++)for(let j of rev[stack[i]])if(!live.has(j)){live.add(j);stack.push(j)}
  let order=[0],ids=new Map([[0,0]]),out=[];
  for(let i=0;i<order.length;i++){let x=d[order[i]],t=new Map;for(let [a,j] of [...x.t].sort((a,b)=>a[0]-b[0]))if(live.has(j)){if(!ids.has(j)){ids.set(j,order.length);order.push(j)}t.set(a,ids.get(j))}out.push({accept:x.accept,t})}
  return {d:out,trie:nodes.length,merges,promotes}
 }
 function teacher(d){
  let suffix=new Map,rev=d.map(()=>[]),q0=[];
  for(let i=0;i<d.length;i++){if(d[i].accept){suffix.set(i,[]);q0.push(i)}for(let [t,j] of d[i].t)rev[j].push([i,t])}
  for(let k=0;k<q0.length;k++)for(let [i,t] of rev[q0[k]])if(!suffix.has(i)){suffix.set(i,[t,...suffix.get(q0[k])]);q0.push(i)}
  let q=[],ix=new Set;
  function get(i,s,o,parent,t,e){let k=i+"/"+m.key(s)+"/"+o;if(ix.has(k))return;ix.add(k);q.push({i,s,o,parent,t,e})}
  const adv=(o,ts)=>{for(let t of ts){if(o<0)return -1;o=d[o].t.get(t)??-1}return o};
  function input(k,t,suf=[]){let a=[t];while(k>=0){a.push(q[k].t);k=q[k].parent}return a.reverse().concat(suf)}
  function output(k,e){let a=[e];while(k>=0){a.push(q[k].e);k=q[k].parent}return a.reverse().flat()}
  for(let [h,i] of d[0].t)for(let s of m.init(h))get(i,s,0,-1,h,[]);
  for(let k=0;k<q.length;k++){
   if(q.length>teacherCap)return {cap:q.length};
   let a=q[k];
   for(let [t,j] of d[a.i].t){let r=m.step(a.s,t);
    if(r.bad)return {negative:input(k,t,suffix.get(j)),reason:r.bad,products:q.length};
    for(let b of r.out){let o=adv(a.o,b.e);if(b.s.z===2){
      if(!d[j].accept)throw Error("transducer ended before valid input");
      if(o<0||!d[o].accept)return {imp:[input(k,t),output(k,b.e)],products:q.length};
     }else get(j,b.s,o,k,t,b.e)}
   }
  }
  return {closed:true,products:q.length}
 }
 const hist=[],lasts=[];
 for(let i=0;i<rounds;i++){
  let b=build();if(b.error)return {error:b.error,hist:hist.slice(-10),counts:{P:P.size,N:N.size,I:I.size},lasts:lasts.slice(-5)};
  let a=teacher(b.d);hist.push({i,states:b.d.length,trie:b.trie,P:P.size,N:N.size,I:I.size,products:a.products,kind:a.closed?"closed":a.cap?"cap":a.negative?"negative":"imp"});
  if(a.closed||a.cap)return {closed:!!a.closed,cap:a.cap,hist,dfa:b.d.map(x=>[+x.accept,[...x.t]]),counts:{P:P.size,N:N.size,I:I.size},lasts:lasts.slice(-5)};
  if(a.negative){if(N.has(wk(a.negative)))throw Error("repeated negative");put(N,a.negative);lasts.push({negative:a.negative,reason:a.reason})}
  else {let [w,v]=a.imp;if(!gok(v)){if(N.has(wk(w)))throw Error("repeated guard negative");put(N,w);lasts.push({guard:w,v})}
   else{let k=wk(w)+"=>"+wk(v);if(I.has(k))throw Error("repeated implication");I.set(k,[w,v]);lasts.push({imp:[w,v]})}}
 }
 return {hist,counts:{P:P.size,N:N.size,I:I.size},lasts:lasts.slice(-5)}
}
module.exports={learnInvariant};
if(require.main===module){let [rounds=500,seedSteps=40,seedRuns=3,mergeMode=1,min=4]=process.argv.slice(2).map(Number);let v=learnInvariant(bitModel(),{rounds,seedSteps,seedRuns,mergeMode,min});console.log(JSON.stringify({...v,dfa:v.closed?v.dfa:undefined},null,2))}
