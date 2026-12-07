"use strict";
// Correlated alternating exact projection: one unbounded unary stack, the
// other summarized. Retain the full finite correlation relation on every
// iteration, and annotate the exact stack with its previous suffix summary.
const I=require("./unary_ice.cjs"),P=require("./unary_projection.cjs"),rules=I.rules;
const modes="AEX",alphabet=side=>side==="L"?"#bl":"$rc";
const key=(m,l,r)=>m+"|"+l+"|"+r;
function initial(){return {L:P.unrestricted("L"),R:P.unrestricted("R"),C:new Set([...modes].map(m=>key(m,0,0)))}}
// Initial source-accepted pre-gateway envelope. X is unrestricted except
// for the unary stack shape. All genuine first-gateway paths stay inside.
function initialGuarded(){
 const G=require("./unary_gate_ice.cjs");
 function make(side){const chars=alphabet(side),A=G.product(new Set([chars[0]]),side),go=[];
  for(let i=0;i<A.nodes.length;i++)go.push([...chars].map(a=>A.read(i,a)));
  return {D:{chars,go,start:A.start},A};
 }
 const l=make("L"),r=make("R"),C=new Set(),L=l.D,R=r.D;
 for(const p of P.ctx(L))for(const q of P.ctx(R)){
  const h=l.A.nodes[p][1],v=r.A.rsum(q);
  if(h===7||h===8||v<0)continue;
  C.add(key("X",p,q));
  if(!G.valid.has(v))continue;
  if([1,3,6].includes(h)&&(G.head[v]!==2||h===3))C.add(key("A",p,q));
  if(h!==0&&G.head[v]!==2&&(!G.p10.has(v)||h===3))C.add(key("E",p,q));
 }
 return {L,R,C};
}
function build(side,S){
 const D=S[side],O=S[side==="L"?"R":"L"],C=S.C,chars=D.chars;
 const ctxD=P.ctx(D),ctxO=P.ctx(O),ctrl=[],ids=new Map(),edges=[],syms=[],si=new Map();
 function ok(m,q,s){return side==="L"?C.has(key(m,q,s)):C.has(key(m,s,q))}
 function id(m,q,s){const k=key(m,q,s);if(!ids.has(k)){ids.set(k,ctrl.length);ctrl.push({m,q,s});edges.push([])}return ids.get(k)}
 function sym(c,q){const k=c+"|"+q;if(!si.has(k)){si.set(k,syms.length);syms.push({c,q})}return si.get(k)}
 function annotate(w,q){const u=[];for(let i=w.length-1;i>=0;i--){u.push(sym(w[i],q));q=D.go[q][chars.indexOf(w[i])]}return [q,u.reverse()]}
 const start=id("A",P.read(D,D.start,chars[0]),P.read(O,O.start,O.chars[0])),seed=annotate(chars[0],D.start)[1];
 const byOther=new Map(),byExact=new Map();
 for(let i=0;i<rules.length;i++){
  const t=rules[i],u=side==="L"?t.a:t.b,v=side==="L"?t.c:t.d,ou=side==="L"?t.b:t.a,ov=side==="L"?t.d:t.c;
  for(const z of ou.endsWith(O.chars[0])?[O.start]:ctxO){
   const x=P.read(O,z,ou),y=P.read(O,z,ov),k=t.m+"|"+x;if(!byOther.has(k))byOther.set(k,[]);byOther.get(k).push({i,y});
  }
  for(const z of u.endsWith(chars[0])?[D.start]:ctxD){
   const [x,a]=annotate(u,z),[y,b]=annotate(v,z),k=i+"|"+x;if(!byExact.has(k))byExact.set(k,[]);byExact.get(k).push({y,a,b});
  }
 }
 const trans=[],seen=new Set();
 for(let p=0;p<ctrl.length;p++){
  const t=ctrl[p];for(const {i,y:s} of byOther.get(t.m+"|"+t.s)||[]){
   const r=rules[i];for(const {y:q,a:u,b:v} of byExact.get(i+"|"+t.q)||[]){
    if(!ok(r.n,q,s))continue;const j=id(r.n,q,s),k=[p,j,i,u.join(","),v.join(",")].join("|");
    if(seen.has(k))continue;seen.add(k);trans.push({p,q:j,u,v});
   }
  }
 }
 return {side,D,O,chars,ctrl,trans,start,seed,syms,si};
}
function post(pds,{maxMs=10000,maxStates=200000,maxEdges=3000000,maxDfa=30000}={}){
 const began=Date.now(),go=[],back=[],EPS=-1,N=pds.ctrl.length;let E=0;
 function node(){go.push(new Map());back.push(new Map());return go.length-1}
 for(let i=0;i<N;i++)node();const end=node();
 function add(p,a,q){if(!go[p].has(a))go[p].set(a,new Set());const s=go[p].get(a);if(s.has(q))return false;s.add(q);if(!back[q].has(a))back[q].set(a,new Set());back[q].get(a).add(p);E++;return true}
 add(pds.start,pds.seed[0],end);
 const prefix=new Map(),rr=pds.trans.map(t=>{
  let p=t.q,u=t.v;
  for(let i=0;i<u.length-1;i++){let k=p+"|"+u[i];if(!prefix.has(k)){const q=node();prefix.set(k,q);add(p,u[i],q)}p=prefix.get(k)}
  return {from:p,a:u.at(-1)??EPS,q:t.p,v:t.u};
 });
 if(go.length>maxStates)return {status:"LIMIT_NFA",states:go.length};
 function eps(M,rev=false){let q=[...M],g=rev?back:go;for(let i=0;i<q.length;i++)for(const j of g[q[i]].get(EPS)||[])if(!M.has(j)){M.add(j);q.push(j)}return M}
 function walk(p,w){let s=eps(new Set([p]));for(const a of w){const t=new Set();for(const q of s)for(const j of go[q].get(a)||[])t.add(j);s=eps(t);if(!s.size)break}return s}
 let rounds=0;for(;;){if(Date.now()-began>maxMs||E>maxEdges)return {status:"LIMIT_SAT",rounds,states:go.length,edges:E};let c=0;
  for(const t of rr)for(const q of walk(t.q,t.v))if(add(t.from,t.a,q))c++;
  rounds++;if(!c)break;
 }
 // Read the original characters bottom-up. Their annotations are computed
 // from the old deterministic suffix state, not guessed independently.
 const subsets=[],ids=new Map(),g=[],outs=[];
 function id(S,q){let a=[...S].sort((a,b)=>a-b),k=q+"|"+a.join(",");if(!ids.has(k)){ids.set(k,subsets.length);subsets.push({a,q});g.push([]);outs.push([...new Set(a.filter(i=>i<N&&pds.ctrl[i].q===q).map(i=>pds.ctrl[i].m+"|"+pds.ctrl[i].s))].sort())}return ids.get(k)}
 id(eps(new Set([end]),true),pds.D.start);
 for(let i=0;i<subsets.length;i++){
  if(subsets.length>maxDfa||Date.now()-began>maxMs)return {status:"LIMIT_DFA",rounds,states:go.length,edges:E,subsets:subsets.length};
  const {a,q}=subsets[i];
  for(let j=0;j<3;j++){const c=pds.chars[j],sym=pds.si.get(c+"|"+q),t=new Set();if(sym!==undefined)for(const n of a)for(const x of back[n].get(sym)||[])t.add(x);g[i].push(id(eps(t,true),pds.D.go[q][j]))}
 }
 const D=minimize({chars:pds.chars,go:g,outs,start:0});
 return {status:"OK",rounds,states:go.length,edges:E,subsets:subsets.length,D,ms:Date.now()-began};
}
function minimize(D){
 let outMap=new Map(),cls=D.outs.map(o=>{const k=o.join(",");if(!outMap.has(k))outMap.set(k,outMap.size);return outMap.get(k)});
 for(;;){const map=new Map(),next=cls.map((v,i)=>{const k=[v,...D.go[i].map(j=>cls[j])].join(",");if(!map.has(k))map.set(k,map.size);return map.get(k)});
  if(new Set(cls).size===map.size){cls=next;break}cls=next;
 }
 const n=Math.max(...cls)+1,g=Array(n),outs=Array(n);for(let i=0;i<cls.length;i++){g[cls[i]]=D.go[i].map(j=>cls[j]);outs[cls[i]]=D.outs[i]}
 return {chars:D.chars,go:g,outs,start:cls[D.start]};
}
function gate(S){const D=S.R,rs=new Set([...S.C].filter(k=>k.startsWith("A|")).map(k=>+k.split("|")[2]));return ["rrrrcrcc","rccrcrrc"].map(w=>P.ctx(D).some(q=>rs.has(P.read(D,q,w))))}
function run({maxRounds=20,maxMs=20000,maxDfa=30000,startState=null}={}){
 const began=Date.now(),rows=[];let S=startState||initial();
 for(let i=0;i<maxRounds;i++){
  const side=i%2===0?"L":"R",pds=build(side,S);
  const x=post(pds,{maxMs:maxMs-Date.now()+began,maxDfa});const row={i,side,ctrl:pds.ctrl.length,rules:pds.trans.length,alphabet:pds.syms.length,...x,D:undefined};rows.push(row);
  if(x.status!=="OK")return {status:x.status,rows,S};
  S[side]=x.D;S.C=new Set();
  for(let q=0;q<x.D.outs.length;q++)for(const z of x.D.outs[q]){let [m,s]=z.split("|");S.C.add(side==="L"?key(m,q,s):key(m,s,q))}
  row.dfa=x.D.go.length;row.pairs=S.C.size;row.gate=gate(S);
  if(!row.gate.some(Boolean))return {status:"CLOSED",rows,S};
  if(Date.now()>began+maxMs)return {status:"LIMIT",rows,S};
 }
 return {status:"LIMIT_ROUNDS",rows,S};
}
module.exports={initial,initialGuarded,build,post,minimize,gate,run};
if(require.main===module){
 const [maxRounds=20,maxMs=60000,maxDfa=30000]=process.argv.slice(2).map(Number);
 const s=run({maxRounds,maxMs,maxDfa});console.log(JSON.stringify({...s,S:undefined},null,2));
 if(s.status==="CLOSED")require("fs").writeFileSync("unary-relational-projection-cert.json",JSON.stringify({...s.S,C:[...s.S.C]}));
}
