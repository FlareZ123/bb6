"use strict";
// ICE state merging with exact phase-transducer implication witnesses.
function learnDFA(alphabet,positive,negative,implications){
 const edges=[new Map()],parent=[0],size=[1];
 function word(w){let p=0;for(const a of w){if(!edges[p].has(a)){const i=edges.length;edges[p].set(a,i);edges.push(new Map());parent.push(i);size.push(1)}p=edges[p].get(a)}return p}
 const P=positive.map(word),N=negative.map(word),I=implications.map(([x,y])=>[word(x),word(y)]);
 const find=x=>{while(parent[x]!==x)x=parent[x];return x};
 function labels(){
  const no=new Set(N.map(find)),yes=new Set(P.map(find)),q=[...yes],adj=new Map();
  for(const [x,y] of I){const a=find(x),b=find(y);if(!adj.has(a))adj.set(a,[]);adj.get(a).push(b)}
  for(let i=0;i<q.length;i++){
   const a=q[i];if(no.has(a))return null;
   for(const b of adj.get(a)||[])if(!yes.has(b)){yes.add(b);q.push(b)}
  }return yes;
 }
 if(!labels())return null;
 function merge(a,b){
  const todo=[[a,b]],log=[];
  for(let i=0;i<todo.length;i++){
   let x=find(todo[i][0]),y=find(todo[i][1]);if(x===y)continue;
   if(size[x]<size[y])[x,y]=[y,x];
   log.push([x,y,size[x],edges[x]]);parent[y]=x;size[x]+=size[y];
   const m=new Map(edges[x]);for(const [a,j] of edges[y]){if(m.has(a))todo.push([m.get(a),j]);else m.set(a,j)}edges[x]=m;
  }
  if(labels())return true;
  for(let i=log.length-1;i>=0;i--){const [x,y,s,m]=log[i];parent[y]=y;size[x]=s;edges[x]=m}
  return false;
 }
 let red=[0],merges=0,rejected=0;
 for(;;){
  red=[...new Set(red.map(find))];const rs=new Set(red),blue=new Set();
  for(const r of red)for(const j of edges[r].values()){const x=find(j);if(!rs.has(x))blue.add(x)}
  if(!blue.size)break;
  const b=Math.min(...blue);let ok=false;
  for(const r of red){if(merge(r,b)){merges++;ok=true;break}rejected++}
  if(!ok)red.push(b);
 }
 const yes=labels(),root=find(0),queue=[root],id=new Map([[root,0]]),go=[],accept=[];
 // -1 is the rejecting sink and not a trie state.
 for(let i=0;i<queue.length;i++){
  const p=queue[i];accept.push(p!==-1&&yes.has(p));const row=[];
  for(const a of alphabet){
   const q=p===-1||!edges[p].has(a)?-1:find(edges[p].get(a));
   if(!id.has(q)){id.set(q,id.size);queue.push(q)}row.push(id.get(q));
  }go.push(row);
 }
 return {start:0,go,accept,trieStates:edges.length,merges,rejected};
}
function icePhase(T,makePhaseTransducer,{K=6,initialRounds=20,maxIterations=100,maxMs=7000,maxOracleStates=300000}={}){
 const started=Date.now(),tr=makePhaseTransducer(T,K),{alphabet,nodes}=tr,{H,A,Z,E}=T,ai=new Map(alphabet.map((a,i)=>[a,i]));
 const positive=[],negative=[],implications=[],history=[];
 const word=(L,G)=>[H,...L.slice().reverse().map(x=>-Math.min(x,K)),A,...G.map(x=>Math.min(x,K)),Z];
 positive.push(word([],[]));
 let s=A,L=[],G=[],round=0;
 for(let t=0;round<initialRounds;t++){
  const out=T.step(s,L,G);if(!out)throw Error("bad concrete sample");
  if(s===E&&out[0]===A){positive.push(word(out[1],out[2]));round++}[s,L,G]=out;
 }
 for(const p of [[0],[3,0],[1,1,0],[1,3,0]])negative.push([H,A,...p,Z]);
 function badNext(b,a){
  const left=a>=-K&&a<=-1,right=a>=0&&a<=K;
  if(b===0)return a===H?1:7;
  if(b===1)return left?1:a===A?2:7;
  if(b===2)return right?(a===0?5:a===1?3:a===3?2:4):7;
  if(b===3)return right?(a===0||a>=5?4:a===2?3:2):7;
  if(b===4)return right?4:7;
  if(b===5)return right?5:a===Z?6:7;
  return 7;
 }
 function badWitness(d){
  const q=[[d.start,0]],par=[null],seen=new Set([d.start+"|0"]);
  for(let i=0;i<q.length;i++){
   const [p,b]=q[i];if(b===6&&d.accept[p]){
    const w=[];let j=i;while(par[j]){const [k,a]=par[j];w.push(a);j=k}return w.reverse();
   }
   for(let j=0;j<alphabet.length;j++){
    const a=alphabet[j],v=badNext(b,a);if(v===7)continue;const p2=d.go[p][j],k=p2+"|"+v;if(!seen.has(k)){seen.add(k);q.push([p2,v]);par.push([i,a])}
   }
  }return null;
 }
 function coaccess(d,want){
  const rev=Array.from({length:d.go.length},()=>[]),live=new Set(),q=[];
  for(let i=0;i<d.go.length;i++){if(d.accept[i]===want){live.add(i);q.push(i)}for(const j of d.go[i])rev[j].push(i)}
  for(let i=0;i<q.length;i++)for(const p of rev[q[i]])if(!live.has(p)){live.add(p);q.push(p)}
  return live;
 }
 function implicationWitness(d){
  const pos=coaccess(d,true),neg=coaccess(d,false),q=[[tr.start,d.start,d.start]],par=[null],seen=new Set([q[0].join("|")]),outCache=new Map();
  function output(p,w){const k=p+"|"+w.join(",");if(outCache.has(k))return outCache.get(k);let r=p;for(const a of w)r=d.go[r][ai.get(a)];outCache.set(k,r);return r}
  for(let i=0;i<q.length;i++){
   if(q.length>maxOracleStates||Date.now()-started>maxMs)return {limit:true,states:q.length};
   const [t,p,r]=q[i];
   if(nodes[t].accept&&d.accept[p]&&!d.accept[r]){
    const input=[],out=[];let j=i;
    while(par[j]){const [k,e]=par[j];if(e.read!==null)input.push(e.read);out.push(...e.out.slice().reverse());j=k}
    return {input:input.reverse(),output:out.reverse(),states:q.length};
   }
   for(const e of nodes[t].edges){
    const p2=e.read===null?p:d.go[p][ai.get(e.read)];if(!pos.has(p2))continue;
    const r2=output(r,e.out);if(!neg.has(r2))continue;
    const v=[e.to,p2,r2],k=v.join("|");if(!seen.has(k)){seen.add(k);q.push(v);par.push([i,e])}
   }
  }return {closed:true,states:q.length};
 }
 for(let iteration=0;iteration<maxIterations&&Date.now()-started<maxMs;iteration++){
  const d=learnDFA(alphabet,positive,negative,implications);
  if(!d)return {status:"INCONSISTENT_ICE",K,history,positive:positive.length,negative:negative.length,implications:implications.length,ms:Date.now()-started};
  const row={iteration,states:d.go.length,trie:d.trieStates,merges:d.merges,rejected:d.rejected};
  const bad=badWitness(d);
  if(bad){negative.push(bad);row.kind="negative";row.length=bad.length;history.push(row);continue}
  const a=implicationWitness(d);row.oracle=a.states;
  if(a.limit){row.kind="limit";history.push(row);return {status:"LIMIT_ORACLE",K,history,positive:positive.length,negative:negative.length,implications:implications.length,ms:Date.now()-started}}
  if(a.closed){row.kind="closed";history.push(row);return {status:"CLOSED",K,history,positive:positive.length,negative:negative.length,implications:implications.length,certificate:{alphabet,dfa:d},ms:Date.now()-started}}
  implications.push([a.input,a.output]);row.kind="implication";row.length=[a.input.length,a.output.length];history.push(row);
 }
 return {status:"LIMIT",K,history,positive:positive.length,negative:negative.length,implications:implications.length,ms:Date.now()-started};
}
module.exports={learnDFA,icePhase};
if(require.main===module){const T=require("./factor_search.cjs"),{makePhaseTransducer}=require("./phase_backward.cjs"),fs=require("fs");const [K=6,initialRounds=20,maxIterations=100,maxMs=7000,maxOracleStates=300000]=process.argv.slice(2).map(Number);const out=icePhase(T,makePhaseTransducer,{K,initialRounds,maxIterations,maxMs,maxOracleStates});if(out.certificate)fs.writeFileSync("d116-phase-ice-certificate.json",JSON.stringify(out.certificate,null,2));console.log(JSON.stringify({...out,certificate:undefined},null,2));}
