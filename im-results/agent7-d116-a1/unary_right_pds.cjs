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
 const start=Date.now(),N=pds.controls.length,go=[],final=new Set(),proofs=[];
 function node(){go.push(Array.from({length:4},()=>new Map()));return go.length-1;}
 for(let i=0;i<N;i++)node();
 function add(p,a,q,why){const s=go[p][a];if(s.has(q))return false;s.set(q,proofs.length);proofs.push({p,a,q,why});return true;}
 const sink=node(),end=node();final.add(end);add(sink,0,sink,{kind:"bad"});add(sink,1,sink,{kind:"bad"});add(sink,2,end,{kind:"bad"});
 for(let p=0;p<N;p++)for(const b of bad)if(b.m===pds.controls[p].m){
  let q=p;for(let i=0;i<b.p.length;i++){const j=i===b.p.length-1?sink:node();add(q,ai.get(b.p[i]),j,{kind:"bad"});q=j;}
 }
 const rr=pds.transitions.map(t=>{
  let p=t.p;for(let i=0;i<t.u.length-1;i++){let q=node();add(p,ai.get(t.u[i]),q,{kind:"prefix",t});p=q;}
  return {...t,from:p,a:t.u.length?ai.get(t.u.at(-1)):EPS};
 });
 if(go.length>maxStates)return {status:"LIMIT_STATES",states:go.length};
 function eps(M){const q=[...M.keys()];for(let i=0;i<q.length;i++)for(const [j,e] of go[q[i]][EPS])if(!M.has(j)){M.set(j,[...M.get(q[i]),e]);q.push(j);}return M;}
 function walk(p,w){
  let s=eps(new Map([[p,[]]]));for(const c of w){const t=new Map(),a=ai.get(c);for(const [q,path] of s)for(const [j,e] of go[q][a])if(!t.has(j))t.set(j,[...path,e]);s=eps(t);if(!s.size)break;}return s;
 }
 function acceptingPath(p,w){for(const [q,path] of walk(p,w))if(final.has(q))return path;return null;}
 let round=0;
 for(;;){
  if(Date.now()>start+maxMs||proofs.length>maxEdges)return {status:"LIMIT",round,states:go.length,edges:proofs.length,ms:Date.now()-start};
  let changed=0;
  for(const t of rr)for(const [q,path] of walk(t.q,t.v))if(add(t.from,t.a,q,{kind:"rule",t,path}))changed++;
  round++;
  if(!changed)break;
 }
 const path=acceptingPath(pds.start,"$");
 return {status:path?"BAD_ADMITTED":"CLOSED",round,states:go.length,edges:proofs.length,ms:Date.now()-start,path,proofs,go:go.map(r=>r.map(s=>new Set(s.keys()))),final};
}
function witness(pds,bad,sat,{maxNodes=200000,maxMs=7000}={}){
 const started=Date.now(),path=[],trace=[];let p=pds.start,w="$",proof=sat.path;
 for(let n=0;;n++){
  if(n>maxNodes||Date.now()>started+maxMs)return {status:"LIMIT_WITNESS",nodes:n};
  const b=bad.find(b=>b.m===pds.controls[p].m&&w.startsWith(b.p));
  if(b)return {status:"WITNESS",path,trace,bad:b,nodes:n};
  const i=proof.findIndex(e=>sat.proofs[e].why.kind==="rule");
  if(i<0)throw Error("nonbad accepting base path");
  const e=sat.proofs[proof[i]],{t,path:replacement}=e.why;
  if(p!==t.p||!w.startsWith(t.u))throw Error("invalid provenance prefix");
  for(let j=0;j<i;j++){
   const k=sat.proofs[proof[j]].why;
   if(k.kind!=="prefix"||k.t!==t&&k.t.rule!==t.rule)throw Error("wrong fixed chain");
  }
  if(replacement.some(j=>j>=proof[i]))throw Error("cyclic provenance");
  p=t.q;w=t.v+w.slice(t.u.length);proof=replacement.concat(proof.slice(i+1));
  path.push(t.rule);trace.push({rule:rules[t.rule].l,right:w,control:p});
 }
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
