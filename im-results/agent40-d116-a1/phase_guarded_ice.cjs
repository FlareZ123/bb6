"use strict";
// Learn a regular subset of a structural phase guard with exact implication checks.
function makeBoundaryGuard(T,K,level,alphabet){
 const {H,A,Z}=T,states=[],ids=new Map(),go=[],accept=[];
 // phase 0=start, 1=left, 2=right, 3=accepted end, 4=reject.
 // Right state: previous two token classes, preceding special class,
 // ordinary gap (capped at 8), parser state, right length flag, empty left.
 function state(v){const k=v.join("|");if(!ids.has(k)){ids.set(k,ids.size);states.push(v)}return ids.get(k)}
 const start=state([0]),dead=state([4]),end=state([3]);
 function next(v,a){
  const [mode]=v;
  if(mode===0)return a===H?[1,0,0]:[4];
  if(mode===1){
   const [_,last,nonempty]=v;
   if(a>=-K&&a<=-1){
    const x=-a;
    if(level>=1&&nonempty&&(last===2||last>=4)&&x!==1&&x!==2)return [4];
    return [1,x,1];
   }
   if(a!==A||(level>=1&&nonempty&&last!==1))return [4];
   return [2,0,0,-1,0,0,0,nonempty];
  }
  if(mode!==2)return [4];
  const [_,p2,p,sp,gap,parser,nonempty,leftNonempty]=v;
  if(a===Z){
   if(parser===3)return [4];
   if(level>=1&&(nonempty!==leftNonempty))return [4];
   return [3];
  }
  if(a<0||a>K)return [4];
  if(level>=1&&!nonempty&&(!leftNonempty||a!==1))return [4];
  // parser: 0 normal, 1 pending, 2 stopped safely, 3 bad.
  const parser2=parser===0?(a===0?3:a===1?1:a===3?0:2):
                parser===1?(a===0||a>=5?2:a===2?1:0):parser;
  if(parser2===3)return [4];
  const x=a>=4?4:a;
  if(level>=2&&a===2&&p!==1)return [4];
  if(level>=2&&a===0&&(p!==1||p2!==3))return [4];
  if(level>=3&&(a===0||a===2)){
   const min=a===0?(sp===0?8:sp===2?5:sp===4?3:2):
                     (sp===0?4:sp===2?3:sp===4?3:1);
   if(gap<min)return [4];
  }
  const ordinary=a===1||a===3;
  return [2,p,x,ordinary?sp:x,ordinary?Math.min(8,gap+1):0,parser2,1,leftNonempty];
 }
 for(let i=0;i<states.length;i++){
  const v=states[i];accept.push(v[0]===3);
  go.push(alphabet.map(a=>state(next(v,a))));
 }
 return {start,go,accept,dead,states};
}
function guardedIce(T,makePhaseTransducer,learnDFA,{K=8,level=2,compress=true,initialRounds=20,maxIterations=500,maxMs=7000,maxOracleStates=300000,resume=null}={}){
 const started=Date.now(),tr=makePhaseTransducer(T,K),{alphabet,nodes}=tr,{H,A,Z,E}=T,ai=new Map(alphabet.map((a,i)=>[a,i]));
 const map=a=>compress?(a>=5?5:a<=-5&&a>=-K?-5:a):a,alpha=[...new Set(alphabet.map(map))],mi=new Map(alpha.map((a,i)=>[a,i]));
 const base=makeBoundaryGuard(T,K,level,alphabet);
 const read=(d,w,indices)=>{let p=d.start;for(const a of w)p=d.go[p][indices.get(a)];return d.accept[p]};
 const baseOK=w=>read(base,w,ai);
 const positive=resume?.positive??[],negative=resume?.negative??[],implications=resume?.implications??[],history=[];
 const word=(L,G)=>[H,...L.slice().reverse().map(x=>-Math.min(x,K)),A,...G.map(x=>Math.min(x,K)),Z];
 function addPositive(w){if(!baseOK(w))return false;positive.push(w.map(map));return true}
 if(!resume){
  if(!addPositive(word([],[])))throw Error("guard excludes seed");
  let s=A,L=[],G=[],round=0;
  for(let t=0;round<initialRounds;t++){
   const out=T.step(s,L,G);if(!out)throw Error("bad concrete sample");
   if(s===E&&out[0]===A){const w=word(out[1],out[2]);if(!addPositive(w))return {status:"GUARD_FALSIFIED",K,level,round,word:w};round++}
   [s,L,G]=out;
  }
 }
 function canonical(d){
  let cls=d.accept.map(x=>+x),count=new Set(cls).size;
  for(;;){
   const sig=new Map(),next=Array(d.go.length);
   for(let q=0;q<d.go.length;q++){
    const s=cls[q]+"|"+d.go[q].map(j=>cls[j]).join(",");
    if(!sig.has(s))sig.set(s,sig.size);next[q]=sig.get(s);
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
 const B=canonical(base);
 function combine(d){
  const states=[],ids=new Map(),go=[],accept=[];
  function state(p,b){
   const k=p+"|"+b;if(!ids.has(k)){ids.set(k,ids.size);states.push([p,b])}return ids.get(k);
  }
  state(d.start,B.start);
  for(let i=0;i<states.length;i++){
   const [p,b]=states[i];accept.push(d.accept[p]&&B.accept[b]);
   go.push(alphabet.map((a,j)=>state(d.go[p][mi.get(map(a))],B.go[b][j])));
  }
  return canonical({start:0,go,accept});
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
 const result=(status,extra={})=>({status,K,level,compress,baseStates:B.go.length,history,positive:positive.length,negative:negative.length,implications:implications.length,examples:{positive,negative,implications},ms:Date.now()-started,...extra});
 for(let iteration=0;iteration<maxIterations&&Date.now()-started<maxMs;iteration++){
  const learner=learnDFA(alpha,positive,negative,implications);
  if(!learner)return result("INCONSISTENT_ICE");
  const d=combine(learner),row={iteration,learner:learner.go.length,states:d.go.length,trie:learner.trieStates};
  // Every accepted input is safe for its first phase by construction of B.
  const a=implicationWitness(d);row.oracle=a.states;
  if(a.limit){row.kind="limit";history.push(row);return result("LIMIT_ORACLE")}
  if(a.closed){row.kind="closed";history.push(row);return result("CLOSED",{certificate:{alphabet,dfa:d}})}
  if(!baseOK(a.output)){negative.push(a.input.map(map));row.kind="negative";row.length=a.input.length;row.witness=a;}
  else{implications.push([a.input.map(map),a.output.map(map)]);row.kind="implication";row.length=[a.input.length,a.output.length];}
  history.push(row);
 }
 return result("LIMIT");
}
module.exports={makeBoundaryGuard,guardedIce};
if(require.main===module){const T=require("./factor_search.cjs"),{makePhaseTransducer}=require("./phase_backward.cjs"),{learnDFA}=require("./phase_ice.cjs"),fs=require("fs");const [K=8,level=2,initialRounds=30,maxIterations=300,maxMs=7000]=process.argv.slice(2).map(Number);const out=guardedIce(T,makePhaseTransducer,learnDFA,{K,level,initialRounds,maxIterations,maxMs});if(out.certificate)fs.writeFileSync("d116-phase-guarded-certificate.json",JSON.stringify(out.certificate,null,2));if(out.examples)fs.writeFileSync("d116-phase-guarded-examples.json",JSON.stringify(out.examples,null,2));console.log(JSON.stringify({...out,certificate:undefined,examples:undefined},null,2));}
