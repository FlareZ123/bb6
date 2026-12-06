"use strict";
// Exact rational A-phase then E-phase image; factor abstraction only at round boundaries.
function phaseSaturate(T,{K=6,W=6,N=3000,maxRounds=30,maxMs=7000,maxNodes=300000}={}){
  if(W<2)throw Error("W>=2");
  const {H,A,E,Z}=T,key=w=>w.join(","),parse=s=>s===""?[]:s.split(",").map(Number),L=Array.from({length:K},(_,i)=>-i-1),G=Array.from({length:K+1},(_,i)=>i),start=Date.now();
  const tail=w=>w.slice(-(W-1)),S=new Set(),rounds=[];
  function sampleWord(s,L,G){const w=[H,...L.slice().reverse().map(x=>-Math.min(x,K)),s,...G.map(x=>Math.min(x,K)),Z];for(let i=0;i<w.length;i++)for(let n=1;n<=W&&i+n<=w.length;n++)S.add(key(w.slice(i,i+n)))}
  let s=A,left=[],right=[];sampleWord(s,left,right);
  for(let i=0;i<N;i++){const out=T.step(s,left,right);if(!out)throw Error("bad concrete sample");if(s===E&&out[0]===A)sampleWord(...out);[s,left,right]=out}
  const initial=S.size;
  const rules=T.rules(K).filter(([l,r])=>l.includes(A)).map(([l,r])=>{const i=l.indexOf(A),j=r.findIndex(x=>x===A||x===E);return {x:i?l[0]:null,g:l.slice(i+1),left:r.slice(0,j),marker:r[j],right:r.slice(j+1)}});
  const bad=T.bad.filter(b=>b[0]===A).map(b=>b.slice(1));
  const isPrefix=(x,y)=>x.length<=y.length&&x.every((a,i)=>a===y[i]);
  // E transducer: choose no 2, or guess the rightmost 2 and verify the suffix.
  function eOne(e,a){
    const [mode,x]=e;
    if(mode==="start")return a===H?[[["seek",H],[]],[["moved"],[H,-1,A]]]:[];
    if(mode==="seek"){
      if(a>=0||a===E||a===A||a===H||a===Z)return [];
      const o=[[["seek",a],[x]]];
      if(a===-2)o.push([["moved"],x===H?[H,-1,-1,A]:[-Math.min(-x+1,K),-1,A]]);
      return o;
    }
    if(mode==="moved"){
      if(a===E)return [[["right"],[]]];
      if(a<=-1&&a>=-K&&a!==-2)return [[e,[-a]]];
      return [];
    }
    if(mode==="right"){
      if(a===Z)return [[["end"],[Z]]];
      return a>=0&&a<=K?[[e,[a]]]:[];
    }
    return [];
  }
  function eChunk(e,w){
    let out=[[e,[]]];
    for(const a of w){const o=[];for(const [v,z] of out)for(const [v2,z2] of eOne(v,a))o.push([v2,[...z,...z2]]);out=o}
    return out;
  }
  for(let round=0;round<=maxRounds;round++){
    if(round===maxRounds||Date.now()-start>=maxMs)return {status:"LIMIT",K,W,N,initial,allowed:S.size,rounds,ms:Date.now()-start};
    const states=new Map([["",[]]]);
    for(const f of S){const w=parse(f);if(w.length<=W-1)states.set(f,w)}
    const trans=new Map();
    function go(q,a){
      const k=q+"|"+a;if(trans.has(k))return trans.get(k);
      const w=[...states.get(q),a],v=S.has(key(w))?key(tail(w)):null;
      if(v!==null&&!states.has(v))throw Error("missing suffix state "+v);
      trans.set(k,v);return v;
    }
    const rev=new Map(),Q=[],suffixes=new Map();
    for(const p of states.keys()){
      if(go(p,Z)!==null){Q.push(p);suffixes.set(p,[Z])}
      for(const a of G){const q=go(p,a);if(q!==null){if(!rev.has(q))rev.set(q,[]);rev.get(q).push([p,a])}}
    }
    for(let i=0;i<Q.length;i++)for(const [p,a] of rev.get(Q[i])||[])if(!suffixes.has(p)){Q.push(p);suffixes.set(p,[a,...suffixes.get(Q[i])])}
    // Node = [input DFA state, A transducer control, E transducer control].
    const graph=[],index=new Map(),parents=[];
    function node(v,parent=null){
      const k=JSON.stringify(v);if(index.has(k))return index.get(k);
      const i=graph.length;index.set(k,i);graph.push({v,out:[],accept:false});parents.push(parent);return i;
    }
    node(["",["start"],["start"]]);
    let edges=0;
    for(let i=0;i<graph.length;i++){
      if(graph.length>maxNodes||Date.now()-start>=maxMs)return {status:"LIMIT_GRAPH",K,W,N,initial,allowed:S.size,rounds,nodes:graph.length,edges,ms:Date.now()-start};
      const {v}=graph[i],[q,c,e]=v,[mode,x,g,ended]=c;
      function emit(q2,c2,out,read=null){
        for(const [e2,word] of eChunk(e,out)){
          const j=node([q2,c2,e2],[i,read]);graph[i].out.push([j,word]);edges++;
        }
      }
      function read(a,c2,out=[]){const q2=go(q,a);if(q2!==null)emit(q2,c2,out,a)}
      if(mode==="start"){read(H,["left",H]);continue}
      if(mode==="left"){
        for(const a of L)read(a,["left",a],[x]);
        const q2=go(q,A);if(q2!==null&&suffixes.has(q2))emit(q2,["scan",x,[],false],[],A);
        continue;
      }
      if(mode==="copy"){
        if(ended){if(e[0]==="end")graph[i].accept=true;continue}
        for(const a of [...G,Z]){const q2=go(q,a);if(q2!==null&&(a===Z||suffixes.has(q2)))emit(q2,["copy",null,null,a===Z],[a],a)}
        continue;
      }
      if(mode!=="scan")throw Error("invalid mode");
      const b=bad.find(p=>isPrefix(p,g));
      if(b){
        const path=[];let z=i;while(parents[z]){const [p,a]=parents[z];if(a!==null)path.push(a);z=p}
        const word=[...path.reverse(),...(ended?[]:suffixes.get(q))];
        return {status:"BAD_ADMITTED",K,W,N,initial,allowed:S.size,rounds,bad:[A,...b],word,nodes:graph.length,edges,ms:Date.now()-start}
      }
      const relevant=rules.filter(r=>r.x===null||r.x===x),matched=relevant.filter(r=>isPrefix(r.g,g));
      if(matched.length){
        for(const r of matched){
          const l=[...(r.x===null?[x]:[]),...r.left],g2=[...r.right,...g.slice(r.g.length)];
          if(r.marker===A){if(!l.length)throw Error("lost buffered left token");emit(q,["scan",l.at(-1),g2,ended],l.slice(0,-1))}
          else emit(q,["copy",null,null,ended],[...l,E,...g2]);
        }
      }else if(!ended&&[...relevant.map(r=>r.g),...bad].some(p=>isPrefix(g,p))){
        for(const a of [...G,Z]){const q2=go(q,a);if(q2!==null&&(a===Z||suffixes.has(q2)))emit(q2,["scan",x,[...g,a],a===Z],[],a)}
      }else throw Error("unhandled scan "+JSON.stringify(c));
    }
    // Keep only successful complete phase outputs; all other paths are dead.
    const back=Array.from({length:graph.length},()=>[]),live=new Set(),todo=[];
    for(let i=0;i<graph.length;i++){
      if(graph[i].accept){live.add(i);todo.push(i)}
      for(const [j] of graph[i].out)back[j].push(i)
    }
    for(let i=0;i<todo.length;i++)for(const p of back[todo[i]])if(!live.has(p)){live.add(p);todo.push(p)}
    if(!live.has(0))throw Error("no accepted phase output");
    const added=new Set(),seen=new Set(["0|"]),work=[[0,[]]];
    for(let i=0;i<work.length;i++){
      if(work.length>maxNodes||Date.now()-start>=maxMs)return {status:"LIMIT_OUTPUT",K,W,N,initial,allowed:S.size,rounds,nodes:graph.length,edges,outputStates:work.length,ms:Date.now()-start};
      const [p,h]=work[i];
      for(const [j,w] of graph[p].out){
        if(!live.has(j))continue;let v=h;
        for(const a of w){const u=[...v,a];for(let n=1;n<=u.length;n++){const f=key(u.slice(-n));if(!S.has(f))added.add(f)}v=tail(u)}
        const k=j+"|"+key(v);if(!seen.has(k)){seen.add(k);work.push([j,v])}
      }
    }
    rounds.push({round,dfa:states.size,nodes:graph.length,edges,live:live.size,outputStates:work.length,added:added.size});
    if(!added.size)return {status:"CLOSED",K,W,N,initial,allowed:S.size,rounds,certificate:{K,W,allowed:[...S].sort()},ms:Date.now()-start};
    for(const f of added)S.add(f);
  }
}
module.exports=phaseSaturate;
if(require.main===module){const T=require("./factor_search.cjs"),fs=require("fs");const [K=6,W=6,N=3000,maxRounds=30,maxMs=7000,maxNodes=300000]=process.argv.slice(2).map(Number);const out=phaseSaturate(T,{K,W,N,maxRounds,maxMs,maxNodes});if(out.certificate)fs.writeFileSync("d116-phase-factor-certificate.json",JSON.stringify(out.certificate,null,2));console.log(JSON.stringify({...out,certificate:undefined},null,2));}
