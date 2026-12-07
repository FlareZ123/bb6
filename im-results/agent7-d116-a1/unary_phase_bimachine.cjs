"use strict";
// Bimachine abstraction: both exact finite-horizon bad-language contexts.
// A word is allowed iff each annotated (prefix state, char, suffix state)
// occurs in the selected finite relation, and both endpoint states are allowed.
const P=require("./unary_phase.cjs"),T=require("./unary_factor.cjs");
const D=P.alphabet.length,ai=new Map([...P.alphabet].map((x,i)=>[x,i]));
function reverse(d,lim=100000){
 const N=d.go.length,rev=Array.from({length:D},()=>Array.from({length:N},()=>[]));
 for(let i=0;i<N;i++)for(let a=0;a<D;a++)rev[a][d.go[i][a]].push(i);
 const states=[],idx=new Map(),go=[],acc=[];
 function add(s){const k=s.join(",");if(!idx.has(k)){idx.set(k,states.length);states.push(s);}return idx.get(k);}
 add(d.accept.flatMap((x,i)=>x?[i]:[]));let max=0;
 for(let i=0;i<states.length;i++){
  if(states.length>lim)return {limit:true,states:states.length,max};
  const s=states[i];max=Math.max(max,s.length);acc.push(s.includes(d.start));
  go.push(Array.from({length:D},(_,a)=>add(s.flatMap(j=>rev[a][j]).sort((a,b)=>a-b))));
 }
 return {...P.canonical({start:0,go,accept:acc}),max};
}
function bimachine(tr,d,r,{N=0,maxRounds=100,maxNodes=500000,maxMs=7000,maxTriples=1000000}={}){
 const started=Date.now(),M=r.go.length,allowed=new Set(),starts=new Set(),finals=new Set(),rows=[];
 const id=(f,a,g)=>(f*D+a)*M+g;
 function addWord(w){
  const suffix=[r.start];for(let i=w.length-1;i>=0;i--)suffix.push(r.go[suffix.at(-1)][ai.get(w[i])]);suffix.reverse();starts.add(suffix[0]);
  let f=d.start;for(let i=0;i<w.length;i++){const a=ai.get(w[i]);allowed.add(id(f,a,suffix[i+1]));f=d.go[f][a];}
  if(d.accept[f])throw Error("actual sample bad");finals.add(f);
 }
 addWord(T.seed);let t=[false,[],[]],n=0;
 for(let i=0;n<N;i++){const u=T.token(...t);if(t[0]&&!u[0]){addWord(T.enc(...u));n++;}t=u;}
 const initial=allowed.size;
 for(let round=0;round<=maxRounds;round++){
  if(round===maxRounds||Date.now()-started>maxMs||allowed.size>maxTriples)return {status:"LIMIT",initial,allowed:allowed.size,rows,ms:Date.now()-started};
  const index=new Map();
  for(const k of allowed){const g=k%M,v=(k-g)/M,a=v%D,f=(v-a)/D,g0=r.go[g][a],key=(f*M+g0)*D+a;if(!index.has(key))index.set(key,[]);index.get(key).push(g);}
  const graph=[],idx=new Map(),parents=[],roots=new Set();
  function node(t,f,g,o,parent=null){
   const key=t+"|"+f+"|"+g+"|"+o;if(idx.has(key))return idx.get(key);
   const i=graph.length;idx.set(key,i);graph.push({t,f,g,o,back:[],accept:false});parents.push(parent);return i;
  }
  for(const g of starts)roots.add(node(tr.start,d.start,g,d.start));
  let edges=0;const good=[];
  for(let i=0;i<graph.length;i++){
   if(graph.length>maxNodes||Date.now()-started>maxMs)return {status:"LIMIT_GRAPH",initial,allowed:allowed.size,rows,round,nodes:graph.length,edges,ms:Date.now()-started};
   const v=graph[i],{t,f,g,o}=v;
   if(tr.nodes[t].accept&&g===r.start&&finals.has(f)){
    if(d.accept[o]){
     let input="",output="",p=i;while(parents[p]){const [j,e]=parents[p];input=(e.read||"")+input;output=e.out+output;p=j;}
     return {status:"BAD_ADMITTED",initial,allowed:allowed.size,rows,round,nodes:graph.length,edges,input,output,ms:Date.now()-started};
    }
    v.accept=true;good.push(i);
   }
   for(const e of tr.nodes[t].edges){
    const o2=P.read(d,o,e.out);
    if(e.read===null){const j=node(e.to,f,g,o2,[i,e]);graph[j].back.push([i,e.out]);edges++;}
    else{
     const a=ai.get(e.read),f2=d.go[f][a];
     for(const g2 of index.get((f*M+g)*D+a)||[]){const j=node(e.to,f2,g2,o2,[i,e]);graph[j].back.push([i,e.out]);edges++;}
    }
   }
  }
  const work=[],seen=new Set();let addFinal=0,addStart=0,addTriple=0;
  function push(p,g){const k=p*M+g;if(!seen.has(k)){seen.add(k);work.push([p,g]);}}
  for(const p of good){push(p,r.start);if(!finals.has(graph[p].o)){finals.add(graph[p].o);addFinal++;}}
  for(let i=0;i<work.length;i++){
   if(work.length>maxNodes||Date.now()-started>maxMs)return {status:"LIMIT_REVERSE",initial,allowed:allowed.size,rows,round,nodes:graph.length,edges,annotations:work.length,ms:Date.now()-started};
   const [p,g]=work[i];
   if(roots.has(p)&&!starts.has(g)){starts.add(g);addStart++;}
   for(const [j,w] of graph[p].back){
    let h=g,f=graph[j].o;const fs=[f];for(const c of w){f=d.go[f][ai.get(c)];fs.push(f);}
    for(let k=w.length-1;k>=0;k--){const a=ai.get(w[k]),key=id(fs[k],a,h);if(!allowed.has(key)){allowed.add(key);addTriple++;}h=r.go[h][a];}
    push(j,h);
   }
  }
  rows.push({round,nodes:graph.length,edges,good:good.length,annotations:work.length,addTriple,addStart,addFinal,allowed:allowed.size,starts:starts.size,finals:finals.size});
  if(!addTriple&&!addStart&&!addFinal)return {status:"CLOSED",initial,allowed:allowed.size,rows,ms:Date.now()-started,certificate:{d,r,allowed:[...allowed],starts:[...starts],finals:[...finals]}};
 }
}
module.exports={reverse,bimachine};
if(require.main===module){
 const F=require("./unary_phase_forward.cjs"),[h=3,N=100,maxRounds=100,maxMs=7000,maxNodes=500000]=process.argv.slice(2).map(Number),tr=P.makePhase(),q=F.horizon(tr,h,maxNodes,Date.now()+maxMs);if(q.limit){console.log(JSON.stringify(q));process.exit(0);}
 const r=reverse(q.d,maxNodes);if(r.limit){console.log(JSON.stringify(r));process.exit(0);}
 const s=bimachine(tr,q.d,r,{N,maxRounds,maxMs,maxNodes});if(s.certificate)require("fs").writeFileSync("unary-bimachine-cert.json",JSON.stringify(s.certificate));console.log(JSON.stringify({h,N,forward:q.d.go.length,reverse:r.go.length,...s,certificate:undefined},null,2));
}
