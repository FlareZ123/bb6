"use strict";
// D116 A1-hole cap/forbidden-factor invariant search and independent checker.
function factorTool() {
  const H=-100,A=-101,E=-102,Z=-103;
  const key=w=>w.join(",");
  const parse=k=>k.split(",").map(Number);
  const bad=[[A,0],[A,3,0],[A,1,1,0],[A,1,3,0],[E,0]];
  function rules(K){
    if(!Number.isInteger(K)||K<4||K>=90)throw Error("cap must be 4..89");
    const R=new Map(),cap=x=>Math.min(x,K),add=(l,r)=>R.set(key(l)+"|"+key(r),[l,r]);
    const dec=(b,d)=>b<K?[b-d]:Array.from({length:d+1},(_,i)=>K-d+i);
    for(const g of [...Array.from({length:K},(_,i)=>i+1),Z]){
      add([A,3,g],[-3,A,g]);add([A,1,1,g],[-3,A,g]);add([A,1,3,g],[-3,-1,A,g]);
    }
    for(const x of [...Array.from({length:K},(_,i)=>i+1),H]){
      const l=x===H?H:-x, bump=x===H?[H,-1,-1]:[-cap(x+1),-1];
      add([l,A,1,2],[...bump,A,1]);add([l,A,1,Z],[...bump,A,Z]);add([l,-2,E],[...bump,A]);
      for(let b=4;b<=K;b++)for(const c of dec(b,1))add([l,A,1,b],[...bump,A,c]);
    }
    add([A,2],[E,1,0]);
    for(let b=4;b<=K;b++)for(const c of dec(b,2))add([A,b],[E,1,c]);
    add([A,Z],[E,1,Z]);
    for(let b=0;b<=K;b++)add([A,1,0,b],[E,cap(b+3)]);
    add([A,1,0,Z],[E,Z]);
    for(let x=1;x<=K;x++)if(x!==2)add([-x,E],[E,x]);
    add([H,E],[H,-1,A]);
    return [...R.values()];
  }
  function valid(w,K){
    const p=w.findIndex(x=>x===A||x===E);
    if(p<0)return false; // every local context here contains the rewritten marker
    return w.slice(0,p).every((x,i)=>(x===H&&i===0)||(x>=-K&&x<=-1)) &&
      w.slice(p+1).every((x,i)=>(x===Z&&i===w.length-p-2)||(x>=0&&x<=K));
  }
  function* predecessors(p,l,r,K){
    // Position i of a forbidden occurrence relative to the replacement r.
    for(let i=1-p.length;i<r.length;i++){
      const lo=Math.max(0,i),hi=Math.min(r.length,i+p.length);
      let match=true;for(let j=lo;j<hi;j++)if(p[j-i]!==r[j]){match=false;break}
      if(!match)continue;
      const left=p.slice(0,Math.max(0,-i)),right=p.slice(Math.min(p.length,r.length-i));
      if(!valid([...left,...r,...right],K))continue;
      const q=[...left,...l,...right];if(valid(q,K))yield q;
    }
  }
  function factors(w,W=w.length){
    const out=[];
    for(let n=1;n<=Math.min(W,w.length);n++)for(let i=0;i+n<=w.length;i++)out.push(key(w.slice(i,i+n)));
    return out;
  }
  function verify(K,F){
    const S=new Set(F.map(key)),covered=w=>factors(w).some(p=>S.has(p)),R=rules(K);
    if(covered([H,A,Z]))return {ok:false,reason:"seed excluded"};
    for(const p of bad)if(!covered(p))return {ok:false,reason:"bad guard admitted",p};
    let checked=0;
    for(const p of F)for(const [l,r] of R)for(const q of predecessors(p,l,r,K)){
      checked++;if(!covered(q))return {ok:false,reason:"closure",p,l,r,q,checked};
    }
    return {ok:true,checked,rules:R.length,patterns:S.size};
  }
  function step(s,L,G){
    const bump=L=>L.length?[1,L[0]+1,...L.slice(1)]:[1,1];
    if(s===A){
      if(!G.length)return [E,L,[1]];
      const [a,...R]=G;
      if(a===0)return null;
      if(a===3)return R[0]===0?null:[A,[3,...L],R];
      if(a===2)return [E,L,[1,0,...R]];
      if(a>=4)return [E,L,[1,a-2,...R]];
      if(!R.length)return [A,bump(L),[]];
      const [b,...T]=R;
      if(b===0)return [E,L,T.length?[T[0]+3,...T.slice(1)]:[]];
      if(b===1)return T[0]===0?null:[A,[3,...L],T];
      if(b===3)return T[0]===0?null:[A,[1,3,...L],T];
      return [A,bump(L),[b===2?1:b-1,...T]];
    }
    if(!L.length)return [A,[1],G];
    const [x,...T]=L;
    if(x===2)return [A,bump(T),G];
    return [E,T,[x,...G]];
  }
  function sample(K,W,N){
    const S=new Set(),D=W+4;
    let s=A,L=[],G=[],mx=0;
    for(let t=0;t<=N;t++){
      const w=[...(L.length<=D?[H]:[]),...L.slice(0,D).reverse().map(x=>-Math.min(x,K)),s,...G.slice(0,D).map(x=>Math.min(x,K)),...(G.length<=D?[Z]:[])];
      for(const p of factors(w,W))S.add(p);
      mx=Math.max(mx,...L.slice(0,3),...G.slice(0,3));
      if(t===N)break;
      const out=step(s,L,G);if(!out)throw Error("reached forbidden guard at "+t);
      [s,L,G]=out;
    }
    return {seen:S,maxToken:mx};
  }
  function search({K=8,W=10,N=20000,maxNodes=50000,maxMs=120000}={}){
    const started=Date.now(),R=rules(K),{seen,maxToken}=sample(K,W,N);
    const B=bad.map(key),known=new Set(),falseSet=new Set(),pending=[],dead=[],obs=[],dep=new Map();
    const isFalse=p=>falseSet.has(p)||seen.has(p);
    const schedule=p=>{if(!known.has(p)){known.add(p);pending.push(p)}};
    const fail=p=>{if(!falseSet.has(p)){falseSet.add(p);dead.push(p)}};
    function choose(i){
      const o=obs[i];if(isFalse(o.p))return;
      const opts=[...new Set(factors(o.q,W))].filter(p=>!isFalse(p));
      if(!opts.length){fail(o.p);return}
      opts.sort((a,b)=>(known.has(b)?1:0)-(known.has(a)?1:0)||parse(a).length-parse(b).length||a.localeCompare(b));
      const f=opts[0];o.witness=f;
      if(!dep.has(f))dep.set(f,[]);
      dep.get(f).push(i);schedule(f);
    }
    B.forEach(schedule);let pn=0,dn=0,expanded=0;
    const stats=()=>({K,W,N,seen:seen.size,maxToken,expanded,known:known.size,false: falseSet.size,obligations:obs.length,pending:pending.length-pn,ms:Date.now()-started});
    while((pn<pending.length||dn<dead.length)&&known.size<maxNodes&&Date.now()-started<maxMs){
      while(dn<dead.length){
        const p=dead[dn++];if(B.includes(p))return {status:"IMPOSSIBLE_WITHIN_FACTOR_TEMPLATE",...stats(),bad:parse(p)};
        for(const i of dep.get(p)||[])if(obs[i].witness===p)choose(i);
        dep.delete(p);
      }
      if(pn===pending.length)break;
      const p=pending[pn++];if(isFalse(p))continue;
      expanded++;
      const Q=new Map();
      for(const [l,r] of R)for(const q of predecessors(parse(p),l,r,K))Q.set(key(q),q);
      for(const q of Q.values()){
        if(isFalse(p))break;
        const i=obs.length;obs.push({p,q,witness:null});choose(i);
      }
    }
    if(pn<pending.length||dn<dead.length)return {status:"LIMIT",...stats()};
    const F=[];
    for(const p of [...known].filter(p=>!isFalse(p)).sort((a,b)=>parse(a).length-parse(b).length||a.localeCompare(b))){
      const w=parse(p);if(!F.some(f=>factors(w).includes(key(f))))F.push(w);
    }
    const audit=verify(K,F);
    if(!audit.ok)return {status:"CHECK_FAILED",...stats(),audit};
    return {status:"CLOSED",...stats(),audit,certificate:{K,forbidden:F}};
  }
  return {H,A,E,Z,bad,rules,predecessors,verify,step,sample,search};
}
const T=factorTool();
module.exports=T;
if(require.main===module){const fs=require("fs");if(process.argv[2]==="verify"){const d=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));const r=T.verify(d.K,d.forbidden);console.log(JSON.stringify(r,null,2));process.exit(r.ok?0:1)}const [K,W,N,maxNodes,maxMs]=process.argv.slice(2).map(Number);const r=T.search({K,W,N,maxNodes,maxMs});console.log(JSON.stringify({...r,certificate:undefined},null,2));if(r.certificate)fs.writeFileSync("d116-factor-certificate.json",JSON.stringify(r.certificate,null,2));}
