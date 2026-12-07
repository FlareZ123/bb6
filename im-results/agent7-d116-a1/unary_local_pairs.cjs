"use strict";
// Exact unary microstep preimages and paired stack-summary closure.
// The left and right abstract states are deterministic word summaries,
// rather than capped natural-number tokens. All local arithmetic is exact.
const T=require("./unary_factor.cjs");
const alphabet="#blAEXrc$",D=alphabet.length,ai=new Map([...alphabet].map((x,i)=>[x,i]));
function read(d,q,w){for(const a of w)q=d.go[q][ai.get(a)];return q;}
function canonical(d){
 let cls=d.accept.map(x=>+x),count=new Set(cls).size;
 for(;;){
  const sig=new Map(),next=Array(d.go.length);
  for(let q=0;q<d.go.length;q++){const s=cls[q]+"|"+d.go[q].map(j=>cls[j]).join(",");if(!sig.has(s))sig.set(s,sig.size);next[q]=sig.get(s);}
  cls=next;if(sig.size===count)break;count=sig.size;
 }
 const rep=new Map();for(let i=0;i<cls.length;i++)if(!rep.has(cls[i]))rep.set(cls[i],i);
 const first=cls[d.start],ids=new Map([[first,0]]),queue=[first],go=[],accept=[];
 for(let i=0;i<queue.length;i++){const q=rep.get(queue[i]);accept.push(d.accept[q]);const row=[];for(const j of d.go[q]){const c=cls[j];if(!ids.has(c)){ids.set(c,ids.size);queue.push(c);}row.push(ids.get(c));}go.push(row);}
 return {start:0,go,accept};
}
function coaccess(d){
 const rev=d.go.map(()=>[]),live=new Set(),q=[];
 for(let i=0;i<d.go.length;i++){if(d.accept[i]){live.add(i);q.push(i);}for(const j of d.go[i])rev[j].push(i);}
 for(let i=0;i<q.length;i++)for(const p of rev[q[i]])if(!live.has(p)){live.add(p);q.push(p);}return live;
}
function preimage(tr,d,b0,maxStates=50000,deadline=Infinity){
 const n=d.go.length,live=coaccess(d),cache=new Map();
 function productEdges(id){
  if(cache.has(id))return cache.get(id);
  const p=Math.floor(id/n),q=id%n,eps=[],out=Array.from({length:D},()=>[]);
  if(live.has(q))for(const e of tr.nodes[p].edges){
   const q2=read(d,q,e.out);if(!live.has(q2))continue;const j=e.to*n+q2;
   if(e.read===null)eps.push(j);else out[ai.get(e.read)].push(j);
  }
  const x={eps,out,accept:tr.nodes[p].accept&&d.accept[q]};cache.set(id,x);return x;
 }
 function closure(ids){const s=new Set(ids),q=[...s];for(let i=0;i<q.length;i++)for(const j of productEdges(q[i]).eps)if(!s.has(j)){s.add(j);q.push(j);}return q.sort((a,b)=>a-b);}
 const states=[],index=new Map(),go=[],accept=[];
 function state(p,b){const k=b+"|"+p.join(",");if(index.has(k))return index.get(k);const i=states.length;states.push([p,b]);index.set(k,i);return i;}
 state(closure([tr.start*n+d.start]),b0.start);let largest=0;
 for(let i=0;i<states.length;i++){
  if(states.length>maxStates||Date.now()>deadline)return {limit:true,states:states.length,products:cache.size,largest};
  const [p,b]=states[i];largest=Math.max(largest,p.length);accept.push(b0.accept[b]||p.some(j=>productEdges(j).accept));
  const row=[];for(let a=0;a<D;a++){const next=[];for(const j of p)next.push(...productEdges(j).out[a]);row.push(state(closure(next),b0.go[b][a]));}go.push(row);
 }
 return {dfa:canonical({start:0,go,accept}),states:states.length,products:cache.size,largest};
}


function localTransducer(){
 const nodes=[{edges:[],accept:false},{edges:[],accept:false},{edges:[],accept:false},{edges:[],accept:true}];
 const edge=(p,read,to,out)=>nodes[p].edges.push({read,to,out});
 const node=()=>{nodes.push({edges:[],accept:false});return nodes.length-1;};
 edge(0,"#",1,"#");for(const a of "bl")edge(1,a,1,a);
 for(const a of "rc")edge(2,a,2,a);edge(2,"$",3,"$");
 for(const [l,r] of T.rules){
  let p=l.startsWith("#")?0:1;
  for(let i=0;i<l.length;i++){const j=i===l.length-1?(l.endsWith("$")?3:2):node();edge(p,l[i],j,i===l.length-1?r:"");p=j;}
 }
 return {alphabet,start:0,nodes};
}
function badDFA({gates=false}={}){
 const patterns=T.bad.concat(gates?["Arrrrcrcc","Arccrcrrc"]:[]);
 const trie=new Set(patterns.flatMap(w=>Array.from({length:w.length},(_,i)=>w.slice(0,i+1))));
 const states=["start"],ids=new Map([["start",0]]),go=[],accept=[];
 function id(s){if(!ids.has(s)){ids.set(s,states.length);states.push(s);}return ids.get(s)}
 for(let i=0;i<states.length;i++){
  const p=states[i];accept.push(p==="yes");const row=[];
  for(const a of alphabet){let q="dead";
   if(p==="start"&&a==="#")q="left";
   else if(p==="left"){
    if("bl".includes(a))q="left";else if(trie.has(a))q=a;
   }else if(p==="found"){if("rc".includes(a))q="found";else if(a==="$")q="yes";}
   else if(trie.has(p)&&trie.has(p+a))q=patterns.includes(p+a)?"found":p+a;
   row.push(id(q));
  }go.push(row);
 }return canonical({start:0,go,accept});
}
function summaries(d,maxStates=500000,deadline=Infinity){
 const rev=Array.from({length:D},()=>d.go.map(()=>[]));
 for(let p=0;p<d.go.length;p++)for(let a=0;a<D;a++)rev[a][d.go[p][a]].push(p);
 const Q=[],qidx=new Map(),qgo=[];
 function qid(s){const k=s.join(",");if(!qidx.has(k)){qidx.set(k,Q.length);Q.push(s);qgo.push(Array(D).fill(-1));}return qidx.get(k);}
 function qstep(q,a){const j=ai.get(a);if(qgo[q][j]===-1)qgo[q][j]=qid(Q[q].flatMap(p=>rev[j][p]).sort((a,b)=>a-b));return qgo[q][j];}
 function qread(q,w){for(let i=w.length-1;i>=0;i--)q=qstep(q,w[i]);return q;}
 const emptyQ=qid(d.accept.flatMap((x,i)=>x?[i]:[])),q0=qstep(emptyQ,"$");
 const right=[q0],seenR=new Set(right);
 for(let i=0;i<right.length;i++){if(right.length>maxStates||Date.now()>deadline)return {limit:true,right:right.length};for(const a of "rc"){const j=qstep(right[i],a);if(!seenR.has(j)){seenR.add(j);right.push(j);}}}
 const p0=read(d,d.start,"#"),left=[p0],seenL=new Set(left);
 for(let i=0;i<left.length;i++)for(const a of "bl"){const j=read(d,left[i],a);if(!seenL.has(j)){seenL.add(j);left.push(j);}}
 return {Q,qgo,qread,left,right,emptyQ,p0,q0};
}
function closure(d,{maxPairs=2000000,maxStates=500000,maxMs=7000}={}){
 const start=Date.now(),s=summaries(d,maxStates,start+maxMs);
 if(s.limit)return {status:"LIMIT_SUMMARIES",...s,ms:Date.now()-start};
 const {Q,qread,left,right,emptyQ,p0,q0}=s;
 const rules=T.rules.map(([l,r])=>{
  const i=l.search(/[AEX]/),j=r.search(/[AEX]/),lm=l[i],rm=r[j],
   a=l.slice(0,i),b=l.slice(i+1),c=r.slice(0,j),e=r.slice(j+1),L=new Map(),R=new Map();
  function add(m,x,y){if(!m.has(x))m.set(x,new Set());m.get(x).add(y);}
  for(const p of a.startsWith("#")?[d.start]:left)add(L,read(d,p,a),read(d,p,c));
  for(const q of b.endsWith("$")?[emptyQ]:right)add(R,qread(q,b),qread(q,e));
  return {lm,rm,L,R,l,r};
 });
 const nodes=[],idx=new Map(),parents=[];
 function node(m,p,q,parent=null){const k=m+"|"+p+"|"+q;if(idx.has(k))return idx.get(k);const j=nodes.length;idx.set(k,j);nodes.push([m,p,q]);parents.push(parent);return j;}
 node("A",p0,q0);
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>maxPairs||Date.now()-start>maxMs)return {status:"LIMIT_PAIRS",left:left.length,right:right.length,pairs:nodes.length,expanded:i,ms:Date.now()-start};
  const [m,p,q]=nodes[i];
  if(Q[q].includes(read(d,p,m))){
   const trace=[];let j=i;while(parents[j]){const [k,r]=parents[j];trace.push({rule:r,pair:nodes[j]});j=k;}
   return {status:"BAD_ADMITTED",left:left.length,right:right.length,pairs:nodes.length,expanded:i,bad:nodes[i],trace:trace.reverse(),ms:Date.now()-start};
  }
  for(const {lm,rm,L,R,l} of rules)if(lm===m&&L.has(p)&&R.has(q))for(const p2 of L.get(p))for(const q2 of R.get(q))node(rm,p2,q2,[i,l]);
 }
 return {status:"CLOSED",left:left.length,right:right.length,pairs:nodes.length,ms:Date.now()-start,certificate:{d,Q,nodes}};
}
function run({maxH=50,maxMs=10000,maxStates=100000,gates=false,perH=5000}={}){
 const start=Date.now(),tr=localTransducer(),b0=badDFA({gates}),rows=[];let d=b0;
 for(let h=0;h<=maxH;h++){
  if(Date.now()-start>maxMs)return {status:"LIMIT_TIME",rows,ms:Date.now()-start};
  const s=closure(d,{maxMs:Math.min(perH,maxMs-Date.now()+start),maxStates});
  rows.push({h,dfa:d.go.length,...s,trace:undefined,certificate:undefined,traceLength:s.trace?.length});
  if(s.status==="CLOSED")return {status:"CLOSED",rows,certificate:s.certificate,ms:Date.now()-start};
  if(h===maxH)return {status:"LIMIT_HORIZON",rows,trace:s.trace,ms:Date.now()-start};
  const r=preimage(tr,d,b0,maxStates,start+maxMs);if(r.limit)return {status:"LIMIT_PREIMAGE",rows,detail:r,ms:Date.now()-start};d=r.dfa;
 }
}
module.exports={alphabet,localTransducer,badDFA,preimage,canonical,summaries,closure,run};
if(require.main===module){
 const [maxH=50,maxMs=10000,maxStates=100000,gates=0]=process.argv.slice(2).map(Number);
 const s=run({maxH,maxMs,maxStates,gates:!!gates});
 if(s.certificate)require("fs").writeFileSync("unary-local-pairs-cert.json",JSON.stringify(s.certificate));
 console.log(JSON.stringify({...s,certificate:undefined},null,2));
}
