"use strict";
const P=require("./unary_local_pairs.cjs"),T=require("./unary_factor.cjs");
const D=P.alphabet.length,ai=new Map([...P.alphabet].map((x,i)=>[x,i]));
function summaries(d,maxStates,deadline,window){
 const rev=Array.from({length:D},()=>d.go.map(()=>[]));
 for(let p=0;p<d.go.length;p++)for(let a=0;a<D;a++)rev[a][d.go[p][a]].push(p);
 const Q=[],qidx=new Map(),qgo=[];
 function qid(s){const k=s.join(",");if(!qidx.has(k)){qidx.set(k,Q.length);Q.push(s);qgo.push(Array(D).fill(-1));}return qidx.get(k);}
 function qstep(q,a){const j=ai.get(a);if(qgo[q][j]===-1)qgo[q][j]=qid(Q[q].flatMap(p=>rev[j][p]).sort((a,b)=>a-b));return qgo[q][j];}
 const tail=(s,a)=>(s+a).slice(-window);
 const LS=[],RS=[],li=new Map(),ri=new Map(),lg=[],rg=[];
 function product(v,w,states,idx,go){const k=v+"|"+w;if(!idx.has(k)){idx.set(k,states.length);states.push([v,w]);go.push(Array(D).fill(-1));}return idx.get(k);}
 const lp=(v,w)=>product(v,w,LS,li,lg),rp=(v,w)=>product(v,w,RS,ri,rg);
 const lstep=(p,a)=>{const j=ai.get(a);if(lg[p][j]<0)lg[p][j]=lp(d.go[LS[p][0]][j],tail(LS[p][1],a));return lg[p][j];};
 const rstep=(q,a)=>{const j=ai.get(a);if(rg[q][j]<0)rg[q][j]=rp(qstep(RS[q][0],a),tail(RS[q][1],a));return rg[q][j];};
 function lread(p,w){for(const a of w)p=lstep(p,a);return p;}
 function qread(q,w){for(let i=w.length-1;i>=0;i--)q=rstep(q,w[i]);return q;}
 const emptyQ=rp(qid(d.accept.flatMap((x,i)=>x?[i]:[])),""),q0=rstep(emptyQ,"$");
 const right=[q0],seenR=new Set(right);
 for(let i=0;i<right.length;i++){if(right.length>maxStates||Date.now()>deadline)return {limit:true,right:right.length};for(const a of (RS[right[i]][1].endsWith("$")?"c":"rc")){const j=rstep(right[i],a);if(!seenR.has(j)){seenR.add(j);right.push(j);}}}
 const emptyL=lp(d.start,""),p0=lstep(emptyL,"#"),left=[p0],seenL=new Set(left);
 for(let i=0;i<left.length;i++){if(left.length>maxStates||Date.now()>deadline)return {limit:true,left:left.length};let c=LS[left[i]][1].at(-1);for(const a of (c==="#"?"b":c==="b"?"l":"bl")){const j=lstep(left[i],a);if(!seenL.has(j)){seenL.add(j);left.push(j);}}}
 return {Q,LS,RS,qread,lread,left,right,emptyQ,emptyL,p0,q0};
}
function closure(d,{maxPairs=2000000,maxStates=500000,maxMs=7000,window=4}={}){
 const start=Date.now(),s=summaries(d,maxStates,start+maxMs,window);
 if(s.limit)return {status:"LIMIT_SUMMARIES",...s,ms:Date.now()-start};
 const {Q,LS,RS,qread,lread,left,right,emptyQ,emptyL,p0,q0}=s;
 const rules=T.rules.map(([l,r])=>{
  const i=l.search(/[AEX]/),j=r.search(/[AEX]/),lm=l[i],rm=r[j],
   a=l.slice(0,i),b=l.slice(i+1),c=r.slice(0,j),e=r.slice(j+1),L=new Map(),R=new Map();
  function add(m,x,y){if(!m.has(x))m.set(x,new Set());m.get(x).add(y);}
  for(const p of a.startsWith("#")?[emptyL]:left)add(L,lread(p,a),lread(p,c));
  for(const q of b.endsWith("$")?[emptyQ]:right)add(R,qread(q,b),qread(q,e));
  return {lm,rm,L,R,l,r};
 });
 const nodes=[],idx=new Map(),parents=[];
 function node(m,p,q,parent=null){const k=m+"|"+p+"|"+q;if(idx.has(k))return idx.get(k);const j=nodes.length;idx.set(k,j);nodes.push([m,p,q]);parents.push(parent);return j;}
 node("A",p0,q0);
 for(let i=0;i<nodes.length;i++){
  if(nodes.length>maxPairs||Date.now()-start>maxMs)return {status:"LIMIT_PAIRS",left:left.length,right:right.length,pairs:nodes.length,expanded:i,ms:Date.now()-start};
  const [m,p,q]=nodes[i];
  if(Q[RS[q][0]].includes(d.go[LS[p][0]][ai.get(m)])){
   const trace=[];let j=i;while(parents[j]){const [k,r]=parents[j],n=nodes[j];trace.push({rule:r,pair:[n[0],LS[n[1]],RS[n[2]]]});j=k;}
   return {status:"BAD_ADMITTED",left:left.length,right:right.length,pairs:nodes.length,expanded:i,bad:nodes[i],trace:trace.reverse(),ms:Date.now()-start};
  }
  for(const {lm,rm,L,R,l} of rules)if(lm===m&&L.has(p)&&R.has(q))for(const p2 of L.get(p))for(const q2 of R.get(q))node(rm,p2,q2,[i,l]);
 }
 return {status:"CLOSED",left:left.length,right:right.length,pairs:nodes.length,ms:Date.now()-start,certificate:{d,Q,LS,RS,nodes}};
}
function run({maxH=20,maxMs=10000,maxStates=100000,gates=false,perH=5000,window=4}={}){
 const start=Date.now(),tr=P.localTransducer(),b0=P.badDFA({gates}),rows=[];let d=b0;
 for(let h=0;h<=maxH;h++){
  if(Date.now()-start>maxMs)return {status:"LIMIT_TIME",rows,ms:Date.now()-start};
  const s=closure(d,{maxMs:Math.min(perH,maxMs-Date.now()+start),maxStates,window});
  rows.push({h,dfa:d.go.length,...s,trace:undefined,certificate:undefined,traceLength:s.trace?.length});
  if(s.status==="CLOSED")return {status:"CLOSED",rows,certificate:s.certificate,ms:Date.now()-start};
  if(h===maxH)return {status:"LIMIT_HORIZON",rows,trace:s.trace,ms:Date.now()-start};
  const r=P.preimage(tr,d,b0,maxStates,start+maxMs);if(r.limit)return {status:"LIMIT_PREIMAGE",rows,detail:r,ms:Date.now()-start};d=r.dfa;
 }
}
module.exports={summaries,closure,run};
if(require.main===module){
 const [maxH=20,maxMs=10000,maxStates=100000,gates=0,window=4]=process.argv.slice(2).map(Number);
 const s=run({maxH,maxMs,maxStates,gates:!!gates,window});
 if(s.certificate)require("fs").writeFileSync("unary-local-window-cert.json",JSON.stringify(s.certificate));
 console.log(JSON.stringify({...s,certificate:undefined},null,2));
}
