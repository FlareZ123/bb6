"use strict";
// Alternating exact one-stack projections. No token clipping.
// Each projection is an exact post* PDS saturation with the other stack
// summarized by the previous regular language. All real runs survive.
const I=require("./unary_ice.cjs"),rules=I.rules;
const modes="AEX",bit=m=>1<<modes.indexOf(m);
function alphabet(side){return side==="L"?"#bl":"$rc"}
function unrestricted(side){return {chars:alphabet(side),go:[[0,0,0]],mask:[7],start:0}}
function read(D,q,w){for(let i=w.length-1;i>=0;i--)q=D.go[q][D.chars.indexOf(w[i])];return q}
function ctx(D){const s=read(D,D.start,D.chars[0]),Q=[s],seen=new Set(Q);for(let i=0;i<Q.length;i++)for(let a=1;a<3;a++){const q=D.go[Q[i]][a];if(!seen.has(q)){seen.add(q);Q.push(q)}}return Q}
function build(side,D){
 const a=alphabet(side),other=side==="L"?"R":"L",anchor=D.chars[0],C=ctx(D),ctrl=[],ids=new Map(),edges=[];
 function id(m,s){const k=m+"|"+s;if(!ids.has(k)){ids.set(k,ctrl.length);ctrl.push({m,s});edges.push([])}return ids.get(k)}
 const start=id("A",read(D,D.start,anchor)),T=new Map();
 for(let i=0;i<rules.length;i++){
  const t=rules[i],u=side==="L"?t.a:t.b,v=side==="L"?t.c:t.d,ou=other==="L"?t.a:t.b,ov=other==="L"?t.c:t.d;
  for(const z of ou.endsWith(anchor)?[D.start]:C){
   const x=read(D,z,ou),y=read(D,z,ov);
   if(!(D.mask[x]&bit(t.m))||!(D.mask[y]&bit(t.n)))continue;
   const k=t.m+"|"+x;if(!T.has(k))T.set(k,[]);
   T.get(k).push({i,m:t.n,y,u,v});
  }
 }
 const trans=[],seen=new Set();
 for(let p=0;p<ctrl.length;p++)for(const t of T.get(ctrl[p].m+"|"+ctrl[p].s)||[]){
  const q=id(t.m,t.y),k=[p,q,t.i].join("|");if(seen.has(k))continue;seen.add(k);trans.push({p,q,u:t.u,v:t.v});
 }
 return {side,chars:a,start,ctrl,trans};
}
function post(pds,{maxMs=10000,maxStates=100000,maxEdges=3000000,maxDfa=30000}={}){
 const started=Date.now(),go=[],back=[],EPS="",N=pds.ctrl.length;let E=0;
 function node(){go.push(new Map());back.push(new Map());return go.length-1}
 for(let i=0;i<N;i++)node();const end=node();
 function add(p,a,q){if(!go[p].has(a))go[p].set(a,new Set());const s=go[p].get(a);if(s.has(q))return false;s.add(q);if(!back[q].has(a))back[q].set(a,new Set());back[q].get(a).add(p);E++;return true}
 add(pds.start,pds.chars[0],end);
 const prefix=new Map(),rr=pds.trans.map(t=>{
  let p=t.q,u=t.v;
  for(let i=0;i<u.length-1;i++){let k=p+"|"+u[i];if(!prefix.has(k)){const q=node();prefix.set(k,q);add(p,u[i],q)}p=prefix.get(k)}
  return {from:p,a:u.at(-1)||EPS,q:t.p,v:t.u};
 });
 if(go.length>maxStates)return {status:"LIMIT_NFA",states:go.length};
 function eps(M,rev=false){let q=[...M],g=rev?back:go;for(let i=0;i<q.length;i++)for(const j of g[q[i]].get(EPS)||[])if(!M.has(j)){M.add(j);q.push(j)}return M}
 function walk(p,w){let s=eps(new Set([p]));for(const a of w){const t=new Set();for(const q of s)for(const j of go[q].get(a)||[])t.add(j);s=eps(t);if(!s.size)break}return s}
 let rounds=0;
 for(;;){if(Date.now()-started>maxMs||E>maxEdges)return {status:"LIMIT_SAT",rounds,states:go.length,edges:E};let c=0;
  for(const t of rr)for(const q of walk(t.q,t.v))if(add(t.from,t.a,q))c++;
  rounds++;if(!c)break;
 }
 // Determinize reversed NFA, retaining mode acceptance bits.
 const subsets=[],ids=new Map(),g=[],mask=[];
 function id(S){let a=[...S].sort((a,b)=>a-b),k=a.join(",");if(!ids.has(k)){ids.set(k,subsets.length);subsets.push(a);g.push([]);mask.push(a.reduce((b,i)=>i<N?b|bit(pds.ctrl[i].m):b,0))}return ids.get(k)}
 id(eps(new Set([end]),true));
 for(let i=0;i<subsets.length;i++){
  if(subsets.length>maxDfa||Date.now()-started>maxMs)return {status:"LIMIT_DFA",rounds,states:go.length,edges:E,subsets:subsets.length};
  for(const a of pds.chars){const t=new Set();for(const q of subsets[i])for(const j of back[q].get(a)||[])t.add(j);g[i].push(id(eps(t,true)))}
 }
 const D=minimize({chars:pds.chars,go:g,mask,start:0});
 return {status:"OK",rounds,states:go.length,edges:E,subsets:subsets.length,D,ms:Date.now()-started};
}
function minimize(D){
 let cls=[...D.mask];
 for(;;){const map=new Map(),next=cls.map((v,i)=>{const k=[v,...D.go[i].map(j=>cls[j])].join(",");if(!map.has(k))map.set(k,map.size);return map.get(k)});
  if(new Set(cls).size===map.size){cls=next;break}cls=next;
 }
 const n=Math.max(...cls)+1,g=Array(n),mask=Array(n);for(let i=0;i<cls.length;i++){g[cls[i]]=D.go[i].map(j=>cls[j]);mask[cls[i]]=D.mask[i]}
 return {chars:D.chars,go:g,mask,start:cls[D.start]};
}
function gate(D){return ["rrrrcrcc","rccrcrrc"].map(w=>ctx(D).some(q=>D.mask[read(D,q,w)]&1))}
function run({maxRounds=20,maxMs=20000,maxDfa=30000}={}){
 const start=Date.now(),rows=[];let L=unrestricted("L"),R=unrestricted("R");
 for(let i=0;i<maxRounds;i++){
  const side=i%2===0?"L":"R",pds=build(side,side==="L"?R:L);
  const x=post(pds,{maxMs:maxMs-Date.now()+start,maxDfa});const row={i,side,ctrl:pds.ctrl.length,rules:pds.trans.length,...x,D:undefined};rows.push(row);
  if(x.status!=="OK")return {status:x.status,rows,L,R};
  if(side==="L")L=x.D;else R=x.D;
  row.dfa=x.D.go.length;row.gate=gate(R);
  if(!row.gate.some(Boolean))return {status:"CLOSED",rows,L,R};
  if(Date.now()>start+maxMs)return {status:"LIMIT",rows,L,R};
 }
 return {status:"LIMIT_ROUNDS",rows,L,R};
}
module.exports={unrestricted,read,ctx,build,post,minimize,gate,run};
if(require.main===module){
 const [maxRounds=20,maxMs=60000,maxDfa=30000]=process.argv.slice(2).map(Number);
 const s=run({maxRounds,maxMs,maxDfa});console.log(JSON.stringify({...s,L:undefined,R:undefined},null,2));
 if(s.status==="CLOSED")require("fs").writeFileSync("unary-projection-cert.json",JSON.stringify({L:s.L,R:s.R}));
}
