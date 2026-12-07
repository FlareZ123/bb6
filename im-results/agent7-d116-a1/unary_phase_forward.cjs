"use strict";
// Forward regular saturation on the exact finite-horizon bad-language DFA.
// A candidate is a subautomaton of a fixed DFA, with selected edges/finals.
const P=require("./unary_phase.cjs"),T=require("./unary_factor.cjs");
const D=P.alphabet.length,ai=new Map([...P.alphabet].map((x,i)=>[x,i]));
function horizon(tr,h,maxStates=500000,deadline=Infinity){
 const b0=P.badDFA();let d=b0,rows=[];
 for(let i=0;i<h;i++){const r=P.preimage(tr,d,b0,maxStates,deadline);if(r.limit)return {limit:true,rows,r};d=r.dfa;rows.push(d.go.length);}
 return {d,rows};
}
function sample(tr,d,N=1000){
 const allowed=d.go.map(()=>Array(D).fill(false)),final=d.go.map(()=>false);let t=[false,[],[]],count=0;
 function add(w){let p=d.start;for(const c of w){const a=ai.get(c);allowed[p][a]=true;p=d.go[p][a];}if(d.accept[p])throw Error("actual sample bad");final[p]=true;}
 add(T.seed);
 for(let i=0;count<N;i++){const u=T.token(...t);if(t[0]&&!u[0]){add(T.enc(...u));count++;}t=u;}
 return {allowed,final};
}
function forward(tr,d,{N=0,maxRounds=100,maxNodes=500000,maxMs=7000}={}){
 const start=Date.now(),{allowed,final}=sample(tr,d,N),rows=[];
 const count=()=>allowed.reduce((s,r)=>s+r.filter(Boolean).length,0);
 for(let round=0;round<=maxRounds;round++){
  if(round===maxRounds||Date.now()-start>maxMs)return {status:"LIMIT",rows,ms:Date.now()-start};
  const graph=[],idx=new Map(),parents=[];
  function node(t,q,r,parent=null){const k=t+"|"+q+"|"+r;if(idx.has(k))return idx.get(k);const i=graph.length;idx.set(k,i);graph.push({t,q,r,edges:[],accept:false});parents.push(parent);return i;}
  node(tr.start,d.start,d.start);
  let edgeCount=0;
  for(let i=0;i<graph.length;i++){
   if(graph.length>maxNodes||Date.now()-start>maxMs)return {status:"LIMIT_GRAPH",rows,round,nodes:graph.length,edgeCount,ms:Date.now()-start};
   const g=graph[i],{t,q,r}=g;
   if(tr.nodes[t].accept&&final[q]){
    g.accept=true;
    if(d.accept[r]){
     let input="",output="",p=i;while(parents[p]){const [j,e]=parents[p];input=(e.read||"")+input;output=e.out+output;p=j;}
     return {status:"BAD_ADMITTED",rows,round,nodes:graph.length,input,output,ms:Date.now()-start};
    }
   }
   for(const e of tr.nodes[t].edges){
    let q2=q;if(e.read!==null){const a=ai.get(e.read);if(!allowed[q][a])continue;q2=d.go[q][a];}
    const r2=P.read(d,r,e.out),j=node(e.to,q2,r2,[i,e]);g.edges.push([j,e.out]);edgeCount++;
   }
  }
  const back=graph.map(()=>[]),live=new Set(),todo=[];
  for(let i=0;i<graph.length;i++){if(graph[i].accept){live.add(i);todo.push(i);}for(const [j] of graph[i].edges)back[j].push(i);}
  for(let i=0;i<todo.length;i++)for(const p of back[todo[i]])if(!live.has(p)){live.add(p);todo.push(p);}
  if(!live.has(0))throw Error("empty image");
  let added=0,addedFinal=0;
  for(const i of live){
   const g=graph[i];if(g.accept&&!final[g.r]){final[g.r]=true;addedFinal++;}
   for(const [j,w] of g.edges){if(!live.has(j))continue;let r=g.r;for(const c of w){const a=ai.get(c);if(!allowed[r][a]){allowed[r][a]=true;added++;}r=d.go[r][a];}}
  }
  rows.push({round,nodes:graph.length,edgeCount,live:live.size,added,addedFinal,allowed:count()});
  if(!added&&!addedFinal)return {status:"CLOSED",rows,ms:Date.now()-start,certificate:{d,allowed,final}};
 }
}
module.exports={horizon,forward,sample};
if(require.main===module){const [h=3,N=1000,maxRounds=100,maxMs=7000,maxNodes=500000]=process.argv.slice(2).map(Number),tr=P.makePhase(),r=horizon(tr,h,maxNodes,Date.now()+maxMs);if(r.limit){console.log(JSON.stringify(r));process.exit(0);}const q=forward(tr,r.d,{N,maxRounds,maxMs,maxNodes});if(q.certificate)require("fs").writeFileSync("unary-phase-forward-cert.json",JSON.stringify(q.certificate));console.log(JSON.stringify({h,horizon:r.rows,...q,certificate:undefined},null,2));}
