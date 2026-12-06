"use strict";
// Whole-phase rational relation and exact backward regular preimages.
function makePhaseTransducer(T,K){
 const {H,A,E,Z}=T,L=Array.from({length:K},(_,i)=>-i-1),G=Array.from({length:K+1},(_,i)=>i),alphabet=[H,A,Z,...L,...G];
 const rules=T.rules(K).filter(([l,r])=>l.includes(A)).map(([l,r])=>{const i=l.indexOf(A),j=r.findIndex(x=>x===A||x===E);return {x:i?l[0]:null,g:l.slice(i+1),left:r.slice(0,j),marker:r[j],right:r.slice(j+1)}});
 const bad=T.bad.filter(b=>b[0]===A).map(b=>b.slice(1)),prefix=(x,y)=>x.length<=y.length&&x.every((a,i)=>a===y[i]);
 function eOne(e,a){
  const [mode,x]=e;
  if(mode==="start")return a===H?[[["seek",H],[]],[["moved"],[H,-1,A]]]:[];
  if(mode==="seek"){
   if(a< -K||a> -1)return [];
   const o=[[["seek",a],[x]]];
   if(a===-2)o.push([["moved"],x===H?[H,-1,-1,A]:[-Math.min(-x+1,K),-1,A]]);
   return o;
  }
  if(mode==="moved"){
   if(a===E)return [[["right"],[]]];
   return a>=-K&&a<=-1&&a!==-2?[[e,[-a]]]:[];
  }
  if(mode==="right"){
   if(a===Z)return [[["end"],[Z]]];
   return a>=0&&a<=K?[[e,[a]]]:[];
  }
  return [];
 }
 function eChunk(e,w){
  let out=[[e,[]]];
  for(const a of w){const o=[];for(const [v,z] of out)for(const [v2,z2] of eOne(v,a))o.push([v2,[...z,...z2]]);out=o}
  return out;
 }
 const nodes=[],index=new Map();
 function node(c,e){
  const k=JSON.stringify([c,e]);if(index.has(k))return index.get(k);
  const i=nodes.length;index.set(k,i);nodes.push({c,e,edges:[],accept:false});return i;
 }
 node(["start"],["start"]);
 for(let i=0;i<nodes.length;i++){
  const n=nodes[i],{c,e}=n,[mode,x,g,ended]=c;
  function emit(read,c2,out=[]){for(const [e2,w] of eChunk(e,out))n.edges.push({read,to:node(c2,e2),out:w})}
  if(mode==="start"){emit(H,["left",H]);continue}
  if(mode==="left"){
   for(const a of L)emit(a,["left",a],[x]);
   emit(A,["scan",x,[],false]);continue;
  }
  if(mode==="copy"){
   if(ended){n.accept=e[0]==="end";continue}
   for(const a of [...G,Z])emit(a,["copy",null,null,a===Z],[a]);
   continue;
  }
  if(mode!=="scan")throw Error("bad mode");
  if(bad.some(b=>prefix(b,g)))continue;
  const relevant=rules.filter(r=>r.x===null||r.x===x),matched=relevant.filter(r=>prefix(r.g,g));
  if(matched.length){
   for(const r of matched){
    const l=[...(r.x===null?[x]:[]),...r.left],g2=[...r.right,...g.slice(r.g.length)];
    if(r.marker===A)emit(null,["scan",l.at(-1),g2,ended],l.slice(0,-1));
    else emit(null,["copy",null,null,ended],[...l,E,...g2]);
   }
  }else if(!ended&&[...relevant.map(r=>r.g),...bad].some(p=>prefix(g,p))){
   for(const a of [...G,Z])emit(a,["scan",x,[...g,a],a===Z]);
  }else throw Error("unhandled scan "+JSON.stringify(c));
 }
 // Trim unsuccessful controls; this is important in the preimage subset search.
 const rev=Array.from({length:nodes.length},()=>[]),live=new Set(),todo=[];
 for(let i=0;i<nodes.length;i++){
  if(nodes[i].accept){live.add(i);todo.push(i)}
  for(const e of nodes[i].edges)rev[e.to].push(i);
 }
 for(let i=0;i<todo.length;i++)for(const p of rev[todo[i]])if(!live.has(p)){live.add(p);todo.push(p)}
 const remap=new Map([...live].sort((a,b)=>a-b).map((p,i)=>[p,i]));
 const trimmed=[...remap.keys()].map(p=>({accept:nodes[p].accept,edges:nodes[p].edges.filter(e=>live.has(e.to)).map(e=>({...e,to:remap.get(e.to)}))}));
 return {alphabet,start:remap.get(0),nodes:trimmed,rawNodes:nodes.length};
}
function backwardPhase(T,{K=6,maxRounds=8,maxMs=7000,maxStates=50000,testRounds=30}={}){
 const start=Date.now(),tr=makePhaseTransducer(T,K),{alphabet,nodes}=tr,{H,A,Z}=T,ai=new Map(alphabet.map((a,i)=>[a,i])),D=alphabet.length;
 const step=(d,q,a)=>d.go[q][ai.get(a)];
 const read=(d,q,w)=>{for(const a of w)q=step(d,q,a);return q};
 function badDFA(){
  // 0 start,1 left,2 normal,3 pending,4 safe,5 bad,6 accept,7 dead.
  const go=Array.from({length:8},()=>Array(D).fill(7));
  for(let i=0;i<D;i++){
   const a=alphabet[i],left=a>=-K&&a<=-1,right=a>=0&&a<=K;
   if(a===H)go[0][i]=1;
   if(left)go[1][i]=1;else if(a===A)go[1][i]=2;
   if(right){
    go[2][i]=a===0?5:a===1?3:a===3?2:4;
    go[3][i]=a===0||a>=5?4:a===2?3:2;
    go[4][i]=4;go[5][i]=5;
   }else if(a===Z)go[5][i]=6;
  }
  return {start:0,go,accept:go.map((_,i)=>i===6)};
 }
 function canonical(d){
  let cls=d.accept.map(x=>+x),count=new Set(cls).size;
  for(;;){
   const sig=new Map(),next=Array(d.go.length);
   for(let q=0;q<d.go.length;q++){
    const s=cls[q]+"|"+d.go[q].map(j=>cls[j]).join(",");
    if(!sig.has(s))sig.set(s,sig.size);
    next[q]=sig.get(s);
   }
   cls=next;if(sig.size===count)break;count=sig.size;
  }
  const rep=new Map();for(let i=0;i<cls.length;i++)if(!rep.has(cls[i]))rep.set(cls[i],i);
  const first=cls[d.start],ids=new Map([[first,0]]),queue=[first],go=[],accept=[];
  for(let i=0;i<queue.length;i++){
   const q=rep.get(queue[i]);accept.push(d.accept[q]);const row=[];
   for(const j of d.go[q]){
    const c=cls[j];if(!ids.has(c)){ids.set(c,ids.size);queue.push(c)}row.push(ids.get(c));
   }go.push(row);
  }
  return {start:0,go,accept};
 }
 const B0=canonical(badDFA());
 function coaccess(d){
  const rev=Array.from({length:d.go.length},()=>[]),live=new Set(),q=[];
  for(let i=0;i<d.go.length;i++){if(d.accept[i]){live.add(i);q.push(i)}for(const j of d.go[i])rev[j].push(i)}
  for(let i=0;i<q.length;i++)for(const p of rev[q[i]])if(!live.has(p)){live.add(p);q.push(p)}
  return live;
 }
 // Exact preimage union B0: epsilon-NFA subset construction, lazy product.
 function preimage(d){
  const n=d.go.length,base=n*nodes.length,live=coaccess(d),cache=new Map();
  function productEdges(id){
   if(cache.has(id))return cache.get(id);
   const p=Math.floor(id/n),q=id%n,eps=[],out=Array.from({length:D},()=>[]);
   if(live.has(q))for(const e of nodes[p].edges){
    const q2=read(d,q,e.out);if(!live.has(q2))continue;
    const j=e.to*n+q2;
    if(e.read===null)eps.push(j);else out[ai.get(e.read)].push(j);
   }
   const x={eps,out,accept:nodes[p].accept&&d.accept[q]};cache.set(id,x);return x;
  }
  function closure(ids){
   const s=new Set(ids),q=[...s];
   for(let i=0;i<q.length;i++)for(const j of productEdges(q[i]).eps)if(!s.has(j)){s.add(j);q.push(j)}
   return q.sort((a,b)=>a-b);
  }
  const states=[],index=new Map(),go=[],accept=[];
  function state(p,b){
   const k=b+"|"+p.join(",");if(index.has(k))return index.get(k);
   const i=states.length;states.push([p,b]);index.set(k,i);return i;
  }
  state(closure([tr.start*n+d.start]),B0.start);
  let largest=0;
  for(let i=0;i<states.length;i++){
   if(states.length>maxStates||Date.now()-start>maxMs)return {limit:true,states:states.length,products:cache.size,largest};
   const [p,b]=states[i];largest=Math.max(largest,p.length);accept.push(B0.accept[b]||p.some(j=>productEdges(j).accept));
   const row=[];
   for(let a=0;a<D;a++){
    const next=[];for(const j of p)next.push(...productEdges(j).out[a]);
    row.push(state(closure(next),B0.go[b][a]));
   }
   go.push(row);
  }
  return {dfa:canonical({start:0,go,accept}),states:states.length,products:cache.size,largest};
 }
 // Cross-check the independent graph against genuine exact phase outputs.
 function word(L,G){return [H,...L.slice().reverse().map(x=>-Math.min(x,K)),A,...G.map(x=>Math.min(x,K)),Z]}
 function acceptsPair(input,output){
  const seen=new Set(),q=[[tr.start,0,0]];
  for(let i=0;i<q.length;i++){
   const [p,j,k]=q[i],id=p+"|"+j+"|"+k;if(seen.has(id))continue;seen.add(id);
   if(nodes[p].accept&&j===input.length&&k===output.length)return true;
   for(const e of nodes[p].edges){
    if(e.read!==null&&input[j]!==e.read)continue;
    if(e.out.every((a,h)=>output[k+h]===a))q.push([e.to,j+(e.read===null?0:1),k+e.out.length]);
   }
  }return false;
 }
 let s=A,L=[],G=[],prev=word(L,G),tested=0;
 for(let t=0;tested<testRounds;t++){
  const out=T.step(s,L,G);if(!out)throw Error("bad concrete sample");
  if(s===T.E&&out[0]===A){
   const next=word(out[1],out[2]);if(!acceptsPair(prev,next))throw Error("phase transducer rejects actual round "+tested);
   prev=next;tested++;
  }[s,L,G]=out;
 }
 let d=B0,rows=[];
 const seed=[H,A,Z],seedBad=()=>d.accept[read(d,d.start,seed)];
 for(let round=0;round<=maxRounds;round++){
  const row={round,states:d.go.length,seedBad:seedBad()};rows.push(row);
  if(row.seedBad)return {status:"ABSTRACT_SEED_BAD",K,transducerStates:nodes.length,rawNodes:tr.rawNodes,tested,rows,ms:Date.now()-start};
  if(round===maxRounds||Date.now()-start>maxMs)return {status:"LIMIT",K,transducerStates:nodes.length,rawNodes:tr.rawNodes,tested,rows,ms:Date.now()-start};
  const r=preimage(d);row.nextSubsetStates=r.states;row.nextProductStates=r.products;row.largestSubset=r.largest;
  if(r.limit)return {status:"LIMIT_PREIMAGE",K,transducerStates:nodes.length,rawNodes:tr.rawNodes,tested,rows,ms:Date.now()-start};
  if(JSON.stringify(r.dfa)===JSON.stringify(d))return {status:"CLOSED",K,transducerStates:nodes.length,rawNodes:tr.rawNodes,tested,rows,certificate:{alphabet,dfa:d},ms:Date.now()-start};
  d=r.dfa;
 }
}
module.exports={makePhaseTransducer,backwardPhase};
if(require.main===module){const T=require("./factor_search.cjs"),fs=require("fs");const [K=6,maxRounds=8,maxMs=7000,maxStates=50000,testRounds=30]=process.argv.slice(2).map(Number);const out=backwardPhase(T,{K,maxRounds,maxMs,maxStates,testRounds});if(out.certificate)fs.writeFileSync("d116-phase-backward-certificate.json",JSON.stringify(out.certificate,null,2));console.log(JSON.stringify({...out,certificate:undefined},null,2));}
