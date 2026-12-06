"use strict";
// Least factor-closed abstraction under exact full-word rewrite image.
function saturate(T,{K=6,W=6,N=3000,maxRounds=30,maxMs=7000,maxFactors=150000}={}){
  if(W<2)throw Error("W>=2");
  const {H,Z}=T,key=w=>w.join(","),parse=s=>s===""?[]:s.split(",").map(Number),L=Array.from({length:K},(_,i)=>-i-1),G=Array.from({length:K+1},(_,i)=>i),R=T.rules(K),start=Date.now();
  const S=T.sample(K,W,N).seen,initial=S.size,rounds=[];
  const tail=w=>w.slice(-(W-1));
  for(let round=0;round<=maxRounds;round++){
    const states=new Map([["",[]]]);
    for(const s of S){const w=parse(s);if(w.length<=W-1)states.set(s,w)}
    const trans=new Map();
    function go(q,a){
      const k=q+"|"+a;if(trans.has(k))return trans.get(k);
      const w=[...states.get(q),a],v=S.has(key(w))?key(tail(w)):null;
      if(v!==null&&!states.has(v))throw Error("missing suffix state "+v);
      trans.set(k,v);return v;
    }
    function walk(q,w){for(const a of w){q=go(q,a);if(q===null)break}return q}
    const h=go("",H);if(h===null)throw Error("seed not admitted");
    const P=[h],pSeen=new Set(P);
    for(let i=0;i<P.length;i++)for(const a of L){const q=go(P[i],a);if(q!==null&&!pSeen.has(q)){P.push(q);pSeen.add(q)}}
    const rev=new Map(),Q=[],qSeen=new Set();
    for(const p of states.keys()){
      if(go(p,Z)!==null){Q.push(p);qSeen.add(p)}
      for(const a of G){const q=go(p,a);if(q!==null){if(!rev.has(q))rev.set(q,[]);rev.get(q).push(p)}}
    }
    for(let i=0;i<Q.length;i++)for(const p of rev.get(Q[i])||[])if(!qSeen.has(p)){Q.push(p);qSeen.add(p)}
    const starts=w=>w[0]===H?[""]:P;
    for(const b of T.bad)for(const p of starts(b)){const q=walk(p,b);if(q!==null&&qSeen.has(q))return {status:"BAD_ADMITTED",K,W,N,initial,allowed:S.size,rounds,bad:b,ms:Date.now()-start}}
    if(round===maxRounds||Date.now()-start>=maxMs||S.size>=maxFactors)return {status:"LIMIT",K,W,N,initial,allowed:S.size,rounds,ms:Date.now()-start};
    const added=new Set();let matches=0,expanded=0;
    function emit(h,a){
      const w=[...h,a];for(let n=1;n<=w.length;n++){const s=key(w.slice(-n));if(!S.has(s))added.add(s)}
      return tail(w)
    }
    const memo=new Set();
    function suffix(q,h,d){
      if(!d)return;
      const k=q+"|"+key(h)+"|"+d;if(memo.has(k))return;memo.add(k);expanded++;
      if(go(q,Z)!==null)emit(h,Z);
      for(const a of G){const v=go(q,a);if(v!==null&&qSeen.has(v))suffix(v,emit(h,a),d-1)}
    }
    for(const [l,r] of R)for(const p of starts(l)){
      const q=walk(p,l);if(q===null||(l.at(-1)!==Z&&!qSeen.has(q)))continue;
      matches++;let h=[...states.get(p)];for(const a of r)h=emit(h,a);
      if(l.at(-1)!==Z)suffix(q,h,W-1);
    }
    rounds.push({round,states:states.size,left:P.length,right:Q.length,matches,expanded,added:added.size});
    if(!added.size)return {status:"CLOSED",K,W,N,initial,allowed:S.size,rounds,certificate:{K,W,allowed:[...S].sort()},ms:Date.now()-start};
    for(const s of added)S.add(s);
  }
}
module.exports=saturate;
if(require.main===module){const T=require("./factor_search.cjs"),fs=require("fs");const [K=6,W=6,N=3000,maxRounds=30,maxMs=7000,maxFactors=150000]=process.argv.slice(2).map(Number);const out=saturate(T,{K,W,N,maxRounds,maxMs,maxFactors});if(out.certificate)fs.writeFileSync("d116-factor-saturation-certificate.json",JSON.stringify(out.certificate,null,2));console.log(JSON.stringify({...out,certificate:undefined},null,2));}
