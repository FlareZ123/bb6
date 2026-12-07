"use strict";
// Exact unbounded right pushdown stack, finite left unary summary.
// Counterexamples are refined only on the abstract left stack.
const I=require("./unary_ice.cjs"),G=require("./unary_gate_ice.cjs"),rules=I.rules;
const chars="rc$",ai=new Map([...chars].map((x,i)=>[x,i])),EPS=3;
function makePDS(P){
 const A=G.product(P,"L"),controls=[],ids=new Map(),edges=[];
 function ctrl(m,q){const k=m+"|"+q;if(!ids.has(k)){ids.set(k,controls.length);controls.push({m,q});edges.push([]);}return ids.get(k);}
 function valid(m,q){let h=A.nodes[q][1];return m==="A"?[1,3,6].includes(h):m==="E"?[1,2,3,4,5,6].includes(h):h>=0&&h<=5;}
 const start=ctrl("A",A.root);
 for(const q of A.ctx)for(const m of "AEX")if(valid(m,q))ctrl(m,q);
 const transitions=[],keys=new Set();
 for(let i=0;i<rules.length;i++){
  const r=rules[i];for(const q of r.a.endsWith("#")?[A.start]:A.ctx){
   const x=A.read(q,r.a),y=A.read(q,r.c);if(!valid(r.m,x)||!valid(r.n,y))continue;
   const p=ctrl(r.m,x),s=ctrl(r.n,y),k=p+"|"+s+"|"+i;if(keys.has(k))continue;keys.add(k);
   const z={p,q:s,u:r.b,v:r.d,rule:i};transitions.push(z);edges[p].push(z);
  }
 }
 return {A,controls,transitions,edges,start};
}
function preStar(pds,bad,{maxMs=7000,maxStates=20000,maxEdges=3000000}={}){
 const start=Date.now(),N=pds.controls.length,go=[],final=new Set();
 function node(){go.push(Array.from({length:4},()=>new Set()));return go.length-1;}
 for(let i=0;i<N;i++)node();
 let nEdges=0;
 function add(p,a,q){const s=go[p][a];if(s.has(q))return false;s.add(q);nEdges++;return true;}
 const sink=node(),end=node();final.add(end);add(sink,0,sink);add(sink,1,sink);add(sink,2,end);
 // The bad-prefix automaton permits any remaining right token suffix.
 // A bad word has the required prefix and final anchor $.
 for(let p=0;p<N;p++)for(const b of bad)if(b.m===pds.controls[p].m){
  let q=p;for(let i=0;i<b.p.length;i++){const j=i===b.p.length-1?sink:node();add(q,ai.get(b.p[i]),j);q=j;}
 }
 // Fixed prefix paths for generalized pushdown rule input words.
 const rr=pds.transitions.map(t=>{
  let p=t.p;for(let i=0;i<t.u.length-1;i++){let q=node();add(p,ai.get(t.u[i]),q);p=q;}
  return {...t,from:p,a:t.u.length?ai.get(t.u.at(-1)):EPS};
 });
 if(go.length>maxStates)return {status:"LIMIT_STATES",states:go.length};
 function eps(S){let q=[...S],set=new Set(q);for(let i=0;i<q.length;i++)for(const j of go[q[i]][EPS])if(!set.has(j)){set.add(j);q.push(j);}return set;}
 function walk(p,w){
  let s=eps([p]);for(const c of w){let t=new Set(),a=ai.get(c);for(const q of s)for(const j of go[q][a])t.add(j);s=eps(t);if(!s.size)break;}return s;
 }
 function accepts(p,w){for(const q of walk(p,w))if(final.has(q))return true;return false;}
 let round=0;
 for(;;){
  if(Date.now()>start+maxMs||nEdges>maxEdges)return {status:"LIMIT",round,states:go.length,edges:nEdges,ms:Date.now()-start};
  let changed=0;
  for(const t of rr)for(const q of walk(t.q,t.v))if(add(t.from,t.a,q))changed++;
  round++;
  if(!changed)break;
 }
 return {status:accepts(pds.start,"$")?"BAD_ADMITTED":"CLOSED",round,states:go.length,edges:nEdges,ms:Date.now()-start,accepts,go,final};
}
function witness(pds,bad,sat,{maxNodes=200000,maxMs=7000}={}){
 const started=Date.now(),nodes=[],idx=new Map(),parents=[];
 function node(p,w,parent){const k=p+"|"+w;if(idx.has(k))return idx.get(k);const i=nodes.length;nodes.push([p,w]);idx.set(k,i);parents.push(parent);return i;}
 node(pds.start,"$",null);
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>maxNodes||Date.now()>started+maxMs)return {status:"LIMIT_WITNESS",nodes:nodes.length,expanded:i};
  const [p,w]=nodes[i],b=bad.find(b=>b.m===pds.controls[p].m&&w.startsWith(b.p));
  if(b){let j=i,path=[],trace=[];while(parents[j]){const [k,r]=parents[j];path.push(r);trace.push({rule:rules[r].l,right:nodes[j][1]});j=k;}return {status:"WITNESS",path:path.reverse(),trace:trace.reverse(),bad:b,nodes:nodes.length};}
  for(const t of pds.edges[p]){
   if(!w.startsWith(t.u))continue;const w2=t.v+w.slice(t.u.length);
   if(sat.accepts(t.q,w2))node(t.q,w2,[i,t.rule]);
  }
 }
 throw Error("saturation witness not found");
}
function refine(P,w){
 let l="",added=0,maxLen=0;
 for(let i=w.path.length-1;i>=0;i--){const r=rules[w.path[i]];l=I.weakest(l,r.a,r.c);if(l&&!P.has(l)){P.add(l);added++;maxLen=Math.max(maxLen,l.length);}}
 if(l!==null&&"#".startsWith(l))throw Error("actual path to forbidden right prefix "+JSON.stringify(w.trace));
 return {added,maxLen};
}
function run({maxRounds=1000,maxMs=10000,gates=false,initial=null}={}){
 const start=Date.now(),P=initial||I.init(gates).L,bad=I.init(gates).bad,rows=[];
 for(let round=0;round<=maxRounds;round++){
  const pds=makePDS(P),sat=preStar(pds,bad,{maxMs:maxMs-Date.now()+start});
  const row={round,left:Acount(pds),controls:pds.controls.length,rules:pds.transitions.length,predicates:P.size,status:sat.status,nfa:sat.states,edges:sat.edges,saturationRounds:sat.round};rows.push(row);
  if(sat.status==="CLOSED")return {status:"CLOSED",rows,ms:Date.now()-start,certificate:{P:[...P],bad,controls:pds.controls,transitions:pds.transitions,go:sat.go.map(r=>r.map(s=>[...s])),final:[...sat.final],start:pds.start}};
  if(sat.status!=="BAD_ADMITTED")return {status:sat.status,rows,ms:Date.now()-start,refinement:[...P]};
  const w=witness(pds,bad,sat,{maxMs:maxMs-Date.now()+start});row.depth=w.path?.length;row.witnessNodes=w.nodes;row.bad=w.bad;
  if(w.status!=="WITNESS")return {status:w.status,rows,ms:Date.now()-start,refinement:[...P]};
  if(round===maxRounds||Date.now()>start+maxMs)return {status:"LIMIT_ROUNDS",rows,ms:Date.now()-start,refinement:[...P],trace:w.trace};
  const r=refine(P,w);Object.assign(row,r);if(!r.added)throw Error("no refinement "+JSON.stringify(w));
 }
}
const Acount=pds=>pds.A.nodes.length;
module.exports={makePDS,preStar,witness,refine,run};
if(require.main===module){
 const [maxRounds=1000,maxMs=10000,gates=0]=process.argv.slice(2).map(Number);
 const s=run({maxRounds,maxMs,gates:!!gates});
 if(s.certificate)require("fs").writeFileSync("unary-right-pds-cert.json",JSON.stringify(s.certificate));
 if(s.refinement)require("fs").writeFileSync("unary-right-pds-refinement.json",JSON.stringify(s.refinement));
 console.log(JSON.stringify({...s,certificate:undefined,refinement:undefined},null,2));
}
