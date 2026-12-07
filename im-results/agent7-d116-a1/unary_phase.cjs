"use strict";
// Exact unbounded whole A-to-A phase relation on unary token words.
const T=require("./unary_factor.cjs");
const alphabet="#blArc$",D=alphabet.length,ai=new Map([...alphabet].map((x,i)=>[x,i]));
const prefix=(p,w)=>w.startsWith(p);
function makePhase(){
 const rules=T.rules.filter(([l])=>l.includes("A")).map(([l,r])=>{
  const i=l.indexOf("A"),j=r.search(/[AE]/);
  return {x:l.slice(0,i),g:l.slice(i+1),left:r.slice(i,j),mode:r[j],right:r.slice(j+1)};
 });
 // E transducer reads the A-phase output left-to-right. Guess the last 2
 // (or that there is none), and verify that the moved suffix has no 2.
 function eOne(e,a){
  const [m,nonempty]=e;
  if(m==="start")return a==="#"?[[["seek",false],"#"],[["move"],"#blA"]]:[];
  if(m==="seek"||m==="seekL"){
   if(a==="b")return [[["needL"],"b"],[["pick1",m==="seekL"],""]];
   if(a==="l"&&m==="seekL")return [[e,"l"]];
   return [];
  }
  if(m==="needL")return a==="l"?[[["seekL"],"l"]]:[];
  if(m==="pick1")return a==="l"?[[["pick2",nonempty],""]]:[];
  if(m==="pick2")return a==="l"?[[["pickEnd",nonempty],""]]:[];
  if(m==="pickEnd"){
   const bump=nonempty?"lblA":"blblA";
   if(a==="b")return [[["move1"],bump]];
   if(a==="E")return [[["right0"],bump]];
   return [];
  }
  if(m==="move"){
   if(a==="b")return [[["move1"],""]];
   if(a==="E")return [[["right0"],""]];
   return [];
  }
  if(m==="move1")return a==="l"?[[["moveN1"],"r"]]:[];
  if(m==="moveN1"||m==="moveN3"){
   if(a==="l")return [[[m==="moveN1"?"moveN2":"moveN3"],"r"]];
   if(a==="b")return [[["move1"],"c"]];
   if(a==="E")return [[["right0"],"c"]];
   return [];
  }
  if(m==="moveN2")return a==="l"?[[["moveN3"],"r"]]:[];
  if(m==="right0"||m==="right1"){
   if(a==="r")return [[["right1"],"r"]];
   if(a==="c")return [[["right0"],"c"]];
   if(a==="$"&&m==="right0")return [[["end"],"$"]];
  }
  return [];
 }
 function eChunk(e,w){
  let out=[[e,""]];
  for(const a of w){const o=[];for(const [v,z] of out)for(const [v2,z2] of eOne(v,a))o.push([v2,z+z2]);out=o;}
  return out;
 }
 const nodes=[],index=new Map();
 function node(c,e){
  const k=JSON.stringify([c,e]);if(index.has(k))return index.get(k);
  const i=nodes.length;index.set(k,i);nodes.push({c,e,edges:[],accept:false});return i;
 }
 node(["start"],["start"]);
 for(let i=0;i<nodes.length;i++){
  const n=nodes[i],{c,e}=n,[mode,x,g,ended]=c;
  function emit(read,c2,out=""){for(const [e2,w] of eChunk(e,out))n.edges.push({read,to:node(c2,e2),out:w});}
  if(mode==="start"){emit("#",["left","#"],"#");continue;}
  if(mode==="left"){
   if(x==="#"||x==="l"){emit("b",["left","b"],"b");emit("A",["scan",x,"",false]);}
   if(x==="b"||x==="l")emit("l",["left","l"],"l");
   continue;
  }
  if(mode==="copy"){
   if(ended){n.accept=e[0]==="end";continue;}
   for(const a of "rc$")emit(a,["copy",null,null,a==="$"],a);
   continue;
  }
  if(mode!=="scan")throw Error("bad mode");
  const relevant=rules.filter(r=>!r.x||r.x===x),matched=relevant.filter(r=>prefix(r.g,g));
  if(matched.length>1)throw Error("overlap "+g);
  if(matched.length){
   const r=matched[0],g2=r.right+g.slice(r.g.length),x2=r.left?"l":x;
   if(r.mode==="A")emit(null,["scan",x2,g2,ended],r.left);
   else emit(null,["copy",null,null,ended],r.left+"E"+g2);
  }else if(!ended&&relevant.some(r=>prefix(g,r.g))){
   for(const a of "rc$")emit(a,["scan",x,g+a,a==="$"]);
  }
 }
 const rev=nodes.map(()=>[]),live=new Set(),todo=[];
 for(let i=0;i<nodes.length;i++){if(nodes[i].accept){live.add(i);todo.push(i);}for(const e of nodes[i].edges)rev[e.to].push(i);}
 for(let i=0;i<todo.length;i++)for(const p of rev[todo[i]])if(!live.has(p)){live.add(p);todo.push(p);}
 const remap=new Map([...live].sort((a,b)=>a-b).map((p,i)=>[p,i]));
 const trimmed=[...remap.keys()].map(p=>({accept:nodes[p].accept,edges:nodes[p].edges.filter(e=>live.has(e.to)).map(e=>({...e,to:remap.get(e.to)}))}));
 return {alphabet,start:remap.get(0),nodes:trimmed,rawNodes:nodes.length};
}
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
// AOK complement, exactly on valid A-boundary words. State modes 0 normal,
// 1 pending, 2 accepts rest, 3 fails. The count 5 represents >=5 exactly for
// this parser (not a clipped transition relation).
function badDFA(){
 const states=[],idx=new Map(),go=[],accept=[];
 function state(m,k=0){const s=m+":"+k;if(!idx.has(s)){idx.set(s,states.length);states.push([m,k]);}return idx.get(s);}
 state("start");
 for(let i=0;i<states.length;i++){
  const [m,k]=states[i];accept.push(m==="accept");const row=[];
  for(const a of alphabet){let j=state("dead");
   if(m==="start"&&a==="#")j=state("left0");
   else if((m==="left0"||m==="leftL")&&a==="b")j=state("leftB");
   else if((m==="leftB"||m==="leftL")&&a==="l")j=state("leftL");
   else if((m==="left0"||m==="leftL")&&a==="A")j=state("p0");
   else if(/^p[0-3]$/.test(m)){
    if(a==="r")j=state(m,Math.min(5,k+1));
    else if(a==="c"){
     const v=+m[1],v2=v===0?(k===0?3:k===1?1:k===3?0:2):v===1?(k===0||k>=5?2:k===2?1:0):v;
     j=state("p"+v2);
    }else if(a==="$"&&k===0&&m==="p3")j=state("accept");
   }
   row.push(j);
  }go.push(row);
 }return canonical({start:0,go,accept});
}
function coaccess(d){
 const rev=d.go.map(()=>[]),live=new Set(),q=[];
 for(let i=0;i<d.go.length;i++){if(d.accept[i]){live.add(i);q.push(i);}for(const j of d.go[i])rev[j].push(i);}
 for(let i=0;i<q.length;i++)for(const p of rev[q[i]])if(!live.has(p)){live.add(p);q.push(p);}return live;
}
function acceptsPair(tr,input,output){
 const seen=new Set(),q=[[tr.start,0,0]];
 for(let i=0;i<q.length;i++){const [p,j,k]=q[i],id=p+"|"+j+"|"+k;if(seen.has(id))continue;seen.add(id);
  if(tr.nodes[p].accept&&j===input.length&&k===output.length)return true;
  for(const e of tr.nodes[p].edges){if(e.read!==null&&input[j]!==e.read)continue;if(output.startsWith(e.out,k))q.push([e.to,j+(e.read===null?0:1),k+e.out.length]);}
 }return false;
}
function crosscheck(tr,testRounds=1000){
 let t=[false,[],[]],prev=T.seed,tested=0;
 for(let i=0;tested<testRounds;i++){const u=T.token(...t);if(t[0]&&!u[0]){const next=T.enc(...u);if(!acceptsPair(tr,prev,next))throw Error("phase rejects "+tested+" "+prev+" -> "+next);prev=next;tested++;}t=u;}
 return tested;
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
function backward({maxRounds=20,maxMs=7000,maxStates=100000,testRounds=100}={}){
 const start=Date.now(),tr=makePhase(),tested=crosscheck(tr,testRounds),b0=badDFA(),rows=[];let d=b0;
 for(let round=0;round<=maxRounds;round++){
  const row={round,states:d.go.length,seedBad:d.accept[read(d,d.start,T.seed)]};rows.push(row);
  if(row.seedBad||round===maxRounds||Date.now()-start>maxMs)return {status:row.seedBad?"SEED_BAD":"LIMIT",nodes:tr.nodes.length,rawNodes:tr.rawNodes,tested,rows,ms:Date.now()-start};
  const r=preimage(tr,d,b0,maxStates,start+maxMs);row.subsets=r.states;row.products=r.products;row.largest=r.largest;
  if(r.limit)return {status:"LIMIT_PREIMAGE",nodes:tr.nodes.length,rawNodes:tr.rawNodes,tested,rows,ms:Date.now()-start};
  if(JSON.stringify(r.dfa)===JSON.stringify(d))return {status:"CLOSED",nodes:tr.nodes.length,rawNodes:tr.rawNodes,tested,rows,certificate:d,ms:Date.now()-start};
  d=r.dfa;
 }
}
module.exports={alphabet,makePhase,badDFA,canonical,read,coaccess,acceptsPair,crosscheck,preimage,backward};
if(require.main===module){const [maxRounds=20,maxMs=7000,maxStates=100000,testRounds=100]=process.argv.slice(2).map(Number);const r=backward({maxRounds,maxMs,maxStates,testRounds});if(r.certificate)require("fs").writeFileSync("unary-phase-certificate.json",JSON.stringify(r.certificate));console.log(JSON.stringify({...r,certificate:undefined},null,2));}
