"use strict";
// Exact right stack with suffix-state annotations, regular protective envelope
// at A/E boundaries. Abstract only the left stack.
const I=require("./unary_ice.cjs"),G=require("./unary_gate_ice.cjs"),rules=I.rules;
// Refine left summary by modular additive weights without capping runs.
function leftMod(P,mods){
 const A=G.product(P,"L"),nodes=[],ids=new Map(),go=[];
 function id(q,z){const k=q+"|"+z.join(",");if(!ids.has(k)){ids.set(k,nodes.length);nodes.push([A.nodes[q][0],A.nodes[q][1],q,z]);go.push(new Map());}return ids.get(k)}
 const start=id(A.start,mods.map(()=>0));
 function step(p,x){if(go[p].has(x))return go[p].get(x);const [a,b,q,z]=nodes[p],q2=A.read(q,x);
  const z2=z.map((v,i)=>{const [m,k]=mods[i];let d=k==="b"?+(x==="b"):k==="l"?+(x==="l"):k==="size"?+(x==="b"||x==="l"):k==="twos"?+(x==="b"&&b===2):k==="odd"?+(x==="b"&&(b===1||b===3||b===5)):0;return (v+d)%m;});
  const j=id(q2,z2);go[p].set(x,j);return j;}
 function read(p,w){for(let i=w.length-1;i>=0;i--)p=step(p,w[i]);return p;}
 const root=read(start,"#"),ctx=[root],seen=new Set(ctx);
 for(let i=0;i<ctx.length;i++){const p=ctx[i],b=nodes[p][1];for(const x of b===6?"b":b===0?"l":"bl"){const q=step(p,x);if(!seen.has(q)){seen.add(q);ctx.push(q)}}}
 return {nodes,read,start,root,ctx};
}
function build(P,mods=[]){
 const A=mods.length?leftMod(P,mods):G.product(P,"L"),B=G.product(new Set(["$"]),"R");
 const controls=[],ids=new Map(),edges=[],syms=[],symIds=new Map();
 function sym(c,q){const k=c+"|"+q;if(!symIds.has(k)){symIds.set(k,syms.length);syms.push({c,q});}return symIds.get(k)}
 function annotate(w,q){const u=[];for(let i=w.length-1;i>=0;i--){u.push(sym(w[i],q));q=B.read(q,w[i]);}return [q,u.reverse()]}
 function valid(m,l,r){const h=A.nodes[l][1],q=B.rsum(r);if(q<0||h===7||h===8)return false;
  if(m==="A")return [1,3,6].includes(h)&&G.valid.has(q)&&(G.head[q]!==2||h===3);
  if(m==="E")return h!==0&&G.valid.has(q)&&G.head[q]!==2&&(!G.p10.has(q)||h===3);
  return true;
 }
 function ctrl(m,l,r){const k=m+"|"+l+"|"+r;if(!ids.has(k)){ids.set(k,controls.length);controls.push({m,l,r,bad:m==="A"&&G.gate.has(B.rsum(r))});edges.push([]);}return ids.get(k)}
 const start=ctrl("A",A.root,B.root),seed=annotate("$",B.start)[1];
 const byLeft=new Map();
 for(let i=0;i<rules.length;i++){const t=rules[i];for(const l of t.a.endsWith("#")?[A.start]:A.ctx){
  const x=A.read(l,t.a),y=A.read(l,t.c),k=t.m+"|"+x;if(!byLeft.has(k))byLeft.set(k,[]);
  byLeft.get(k).push({i,y});}}
 const byRight=new Map();
 for(let i=0;i<rules.length;i++){const t=rules[i];for(const r of t.b.endsWith("$")?[B.start]:B.ctx){
  const [x,u]=annotate(t.b,r),[y,v]=annotate(t.d,r);const k=i+"|"+x;if(!byRight.has(k))byRight.set(k,[]);
  byRight.get(k).push({y,u,v});}}
 const transitions=[],keys=new Set();
 for(let p=0;p<controls.length;p++){
  const c=controls[p];if(c.bad)continue;
  for(const {i,y:l} of byLeft.get(c.m+"|"+c.l)||[]){const t=rules[i];
   for(const {y:r,u,v} of byRight.get(i+"|"+c.r)||[]){
    if(!valid(t.n,l,r))continue;
    const q=ctrl(t.n,l,r),key=[p,q,i,u.join(","),v.join(",")].join("|");
    if(keys.has(key))continue;keys.add(key);
    const z={p,q,u,v,rule:i};transitions.push(z);edges[p].push(z);
   }
  }
 }
 return {A,B,controls,transitions,edges,start,seed,syms};
}
const EPS=-1;
function preStar(pds,{maxMs=10000,maxStates=200000,maxEdges=3000000}={}){
 const start=Date.now(),go=[],proofs=[],N=pds.controls.length;
 function node(){go.push(new Map());return go.length-1}
 for(let i=0;i<N;i++)node();
 function add(p,a,q,why){if(!go[p].has(a))go[p].set(a,new Map());const s=go[p].get(a);if(s.has(q))return false;s.set(q,proofs.length);proofs.push({p,a,q,why});return true}
 const sink=node();
 for(let a=0;a<pds.syms.length;a++)add(sink,a,sink,{kind:"bad"});
 for(let p=0;p<N;p++)if(pds.controls[p].bad)add(p,EPS,sink,{kind:"bad"});
 const prefix=new Map(),rr=pds.transitions.map(t=>{
  let p=t.p;
  for(let i=0;i<t.u.length-1;i++){
   const k=p+"|"+t.u[i];if(!prefix.has(k)){const q=node();prefix.set(k,q);add(p,t.u[i],q,{kind:"prefix"});}p=prefix.get(k);
  }
  return {...t,from:p,a:t.u.length?t.u.at(-1):EPS};
 });
 if(go.length>maxStates)return {status:"LIMIT_STATES",states:go.length};
 function eps(M){const q=[...M.keys()];for(let i=0;i<q.length;i++)for(const [j,e] of go[q[i]].get(EPS)||[])if(!M.has(j)){M.set(j,[...M.get(q[i]),e]);q.push(j);}return M;}
 function walk(p,w){let s=eps(new Map([[p,[]]]));for(const a of w){const t=new Map();for(const [q,path] of s)for(const [j,e] of go[q].get(a)||[])if(!t.has(j))t.set(j,[...path,e]);s=eps(t);if(!s.size)break;}return s;}
 let round=0;
 for(;;){
  if(Date.now()>start+maxMs||proofs.length>maxEdges)return {status:"LIMIT",round,states:go.length,edges:proofs.length,ms:Date.now()-start};
  let changed=0;
  for(const t of rr)for(const [q,path] of walk(t.q,t.v))if(add(t.from,t.a,q,{kind:"rule",t,path}))changed++;
  round++;
  if(!changed)break;
 }
 const path=walk(pds.start,pds.seed).get(sink);
 return {status:path?"BAD_ADMITTED":"CLOSED",round,states:go.length,edges:proofs.length,ms:Date.now()-start,path,proofs,go,sink};
}
function witness(pds,sat,{maxNodes=200000,maxMs=7000}={}){
 const start=Date.now(),path=[];let p=pds.start,w=pds.seed,proof=sat.path;
 for(let n=0;;n++){
  if(n>maxNodes||Date.now()>start+maxMs)return {status:"LIMIT_WITNESS",nodes:n};
  if(pds.controls[p].bad)return {status:"WITNESS",path,nodes:n};
  const i=proof.findIndex(e=>sat.proofs[e].why.kind==="rule");if(i<0)throw Error("nonbad accepting base path");
  const e=sat.proofs[proof[i]],{t,path:replacement}=e.why;
  if(p!==t.p||t.u.some((a,j)=>w[j]!==a))throw Error("invalid provenance prefix");
  if(replacement.some(j=>j>=proof[i]))throw Error("cyclic provenance");
  p=t.q;w=t.v.concat(w.slice(t.u.length));proof=replacement.concat(proof.slice(i+1));path.push(t.rule);
 }
}
function refine(P,w){let l="",added=0,maxLen=0;for(let i=w.path.length-1;i>=0;i--){const r=rules[w.path[i]];l=I.weakest(l,r.a,r.c);if(l&&!P.has(l)){P.add(l);added++;maxLen=Math.max(maxLen,l.length);}}if(l!==null&&"#".startsWith(l))throw Error("actual path to gateway");return {added,maxLen}}
function run({maxRounds=1000,maxMs=10000,initial=null,mods=[]}={}){
 const start=Date.now(),P=initial||I.init(true).L,rows=[];
 for(let round=0;round<=maxRounds;round++){
  const pds=build(P,mods),sat=preStar(pds,{maxMs:maxMs-Date.now()+start});
  const row={round,left:pds.A.nodes.length,right:pds.B.nodes.length,controls:pds.controls.length,rules:pds.transitions.length,alphabet:pds.syms.length,predicates:P.size,status:sat.status,nfa:sat.states,edges:sat.edges,saturationRounds:sat.round};rows.push(row);
  if(sat.status==="CLOSED")return {status:"CLOSED",rows,ms:Date.now()-start,certificate:{P:[...P],mods,controls:pds.controls,transitions:pds.transitions,syms:pds.syms,go:sat.go.map(r=>[...r].map(([a,s])=>[a,[...s.keys()]])),sink:sat.sink,start:pds.start,seed:pds.seed}};
  if(sat.status!=="BAD_ADMITTED")return {status:sat.status,rows,ms:Date.now()-start,refinement:[...P]};
  const w=witness(pds,sat,{maxMs:maxMs-Date.now()+start});row.depth=w.path?.length;row.witnessNodes=w.nodes;
  if(w.status!=="WITNESS")return {status:w.status,rows,ms:Date.now()-start,refinement:[...P]};
  if(round===maxRounds||Date.now()>start+maxMs)return {status:"LIMIT_ROUNDS",rows,ms:Date.now()-start,refinement:[...P],path:w.path};
  const r=refine(P,w);Object.assign(row,r);if(!r.added)throw Error("no refinement "+JSON.stringify(w));
 }
}
module.exports={leftMod,build,preStar,witness,refine,run};
if(require.main===module){
 const [maxRounds=1000,maxMs=10000]=process.argv.slice(2).map(Number),s=run({maxRounds,maxMs});
 if(s.certificate)require("fs").writeFileSync("unary-guarded-right-cert.json",JSON.stringify(s.certificate));
 if(s.refinement)require("fs").writeFileSync("unary-guarded-right-refinement.json",JSON.stringify(s.refinement));
 console.log(JSON.stringify({...s,certificate:undefined,refinement:undefined},null,2));
}
