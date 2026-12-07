"use strict";
// Counterexample-guided exact two-stack prefix-predicate abstraction.
// No numeric token clipping: stacks are unary character strings.
const T=require("./unary_factor.cjs"),rev=s=>[...s].reverse().join("");
const rules=T.rules.map(([l,r])=>{
 const i=l.search(/[AEX]/),j=r.search(/[AEX]/);
 return {l,r,m:l[i],n:r[j],a:rev(l.slice(0,i)),b:l.slice(i+1),c:rev(r.slice(0,j)),d:r.slice(j+1)};
});
function automaton(P,chars){
 const nodes=[{w:"",go:new Map(),fail:0}],id=new Map([["",0]]);
 for(const pat of P){let p=0;for(const c of rev(pat)){
  if(!nodes[p].go.has(c)){let j=nodes.length,w=nodes[p].w+c;nodes[p].go.set(c,j);nodes.push({w,go:new Map(),fail:0});id.set(w,j);}p=nodes[p].go.get(c);
 }}
 const q=[];for(const c of chars){if(nodes[0].go.has(c))q.push(nodes[0].go.get(c));else nodes[0].go.set(c,0);}
 for(let i=0;i<q.length;i++){const p=q[i],v=nodes[p];for(const c of chars){if(v.go.has(c)){const j=v.go.get(c);nodes[j].fail=nodes[v.fail].go.get(c);q.push(j);}else v.go.set(c,nodes[v.fail].go.get(c));}}
 const read=(p,w)=>{for(let i=w.length-1;i>=0;i--)p=nodes[p].go.get(w[i]);return p;};
 const has=(p,w)=>nodes[p].w.endsWith(rev(w));
 return {nodes,read,has};
}
function contexts(A,side){
 const chars=side==="L"?"bl":"rc",anchor=side==="L"?"#":"$",q=[A.read(0,anchor)],seen=new Set(q);
 // A context can end partway through a token; retain the exact anchor.
 for(let i=0;i<q.length;i++){for(const a of chars){const j=A.read(q[i],a);if(!seen.has(j)){seen.add(j);q.push(j);}}}
 return q;
}
function badPatterns(gates=false){
 return T.bad.concat(gates?["Arrrrcrcc","Arccrcrrc"]:[]).map(s=>({m:s[0],p:s.slice(1)}));
}
function init(gates=false){
 const bad=badPatterns(gates),L=new Set(["#"]),R=new Set(["$"]);
 for(const r of rules){if(r.a)L.add(r.a);if(r.b)R.add(r.b);}
 for(const b of bad)R.add(b.p);
 return {L,R,bad};
}
function abstract(P,{maxPairs=2000000,maxMs=7000,deadline=Infinity}={}){
 const start=Date.now(),A=automaton(P.L,"#bl"),B=automaton(P.R,"$rc"),L=contexts(A,"L"),R=contexts(B,"R");
 const trans=rules.map(r=>{
  const lm=new Map(),rm=new Map();
  function add(m,x,y){if(!m.has(x))m.set(x,new Set());m.get(x).add(y);}
  for(const p of r.a.endsWith("#")?[0]:L)add(lm,A.read(p,r.a),A.read(p,r.c));
  for(const p of r.b.endsWith("$")?[0]:R)add(rm,B.read(p,r.b),B.read(p,r.d));
  return {lm,rm};
 });
 const nodes=[],idx=new Map(),parent=[];
 function node(m,l,r,p=null){const key=m+"|"+l+"|"+r;if(idx.has(key))return idx.get(key);const i=nodes.length;idx.set(key,i);nodes.push([m,l,r]);parent.push(p);return i;}
 node("A",A.read(0,"#"),B.read(0,"$"));
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>maxPairs||Date.now()>Math.min(deadline,start+maxMs))return {status:"LIMIT",pairs:nodes.length,expanded:i,states:[A.nodes.length,B.nodes.length]};
  const [m,l,r]=nodes[i],bad=P.bad.find(b=>b.m===m&&B.has(r,b.p));
  if(bad){let k=i,path=[];while(parent[k]){const [j,t]=parent[k];path.push(t);k=j;}path.reverse();return {status:"BAD_ADMITTED",pairs:nodes.length,expanded:i,states:[A.nodes.length,B.nodes.length],bad,path};}
  for(let t=0;t<rules.length;t++){
   const s=rules[t],{lm,rm}=trans[t];if(s.m!==m||!lm.has(l)||!rm.has(r))continue;
   for(const l2 of lm.get(l))for(const r2 of rm.get(r))node(s.n,l2,r2,[i,t]);
  }
 }
 return {status:"CLOSED",pairs:nodes.length,states:[A.nodes.length,B.nodes.length],certificate:{L:[...P.L],R:[...P.R],bad:P.bad,nodes}};
}
function weakest(p,a,c){
 if(p===null)return null;
 if(c.startsWith(p))return a;
 if(p.startsWith(c))return a+p.slice(c.length);
 return null;
}
function refine(P,r){
 let l="",q=r.bad.p,added=0,maxLen=0;
 function add(S,p){if(p&& !S.has(p)){S.add(p);added++;maxLen=Math.max(maxLen,p.length);}}
 for(let i=r.path.length-1;i>=0;i--){const s=rules[r.path[i]];l=weakest(l,s.a,s.c);q=weakest(q,s.b,s.d);add(P.L,l);add(P.R,q);}
 if(l!==null&&q!==null&&"#".startsWith(l)&&"$".startsWith(q))throw Error("actual path to forbidden prefix "+r.path.map(i=>rules[i].l).join(" "));
 return {added,maxLen};
}
function run({maxRounds=1000,maxMs=10000,maxPairs=2000000,gates=false,initial=null}={}){
 const start=Date.now(),P=initial||init(gates),rows=[];
 for(let round=0;round<=maxRounds;round++){
  const r=abstract(P,{maxPairs,maxMs:maxMs-Date.now()+start,deadline:start+maxMs});
  let row={round,...r,path:undefined,certificate:undefined,depth:r.path?.length,predicates:[P.L.size,P.R.size]};rows.push(row);
  if(r.status!=="BAD_ADMITTED")return {...r,rows,ms:Date.now()-start};
  if(round===maxRounds||Date.now()-start>maxMs)return {status:"LIMIT_ROUNDS",rows,ms:Date.now()-start,refinement:{L:[...P.L],R:[...P.R],bad:P.bad}};
  const k=refine(P,r);Object.assign(row,k);if(!k.added)throw Error("no refinement "+JSON.stringify(r));
 }
}
module.exports={rules,automaton,init,abstract,weakest,refine,run};
if(require.main===module){
 const [maxRounds=1000,maxMs=10000,maxPairs=2000000,gates=0]=process.argv.slice(2).map(Number);
 const s=run({maxRounds,maxMs,maxPairs,gates:!!gates});
 if(s.certificate)require("fs").writeFileSync("unary-ice-cert.json",JSON.stringify(s.certificate));
 if(s.refinement)require("fs").writeFileSync("unary-ice-refinement.json",JSON.stringify(s.refinement));
 console.log(JSON.stringify({...s,certificate:undefined,refinement:undefined},null,2));
}
