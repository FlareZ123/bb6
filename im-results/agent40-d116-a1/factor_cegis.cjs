"use strict";
// Greedy CEGIS using complete syntax-valid contexts, rather than requiring
// local overlap predecessor windows themselves to contain a forbidden factor.
// LIMIT and GREEDY_DEAD_END are not impossibility results.
function exactContextSearch(T,verify,{K=8,W=8,N=2000,maxIterations=200,maxMs=5000}={}){
  const start=Date.now(),seen=T.sample(K,W,N).seen;
  const F=T.bad.map(p=>[...p]),keys=new Set(F.map(p=>p.join(",")));
  for(let i=0;i<maxIterations&&Date.now()-start<maxMs;i++){
    const audit=verify(T,K,F);
    if(audit.ok)return {status:"CLOSED",iterations:i,certificate:{K,forbidden:F},audit};
    if(!audit.word)return {status:"FAILED",iterations:i,audit};
    const candidates=new Map();
    for(let n=1;n<=Math.min(W,audit.word.length);n++)for(let j=0;j+n<=audit.word.length;j++){
      const p=audit.word.slice(j,j+n),k=p.join(",");
      if(!seen.has(k)&&!keys.has(k))candidates.set(k,p);
    }
    const options=[...candidates.values()].sort((a,b)=>a.length-b.length||a.join(",").localeCompare(b.join(",")));
    if(!options.length)return {status:"GREEDY_DEAD_END",iterations:i,patterns:F.length,audit};
    const p=options[0];F.push(p);keys.add(p.join(","));
  }
  return {status:"LIMIT",patterns:F.length,ms:Date.now()-start};
}
module.exports=exactContextSearch;
if(require.main===module){
  const T=require("./factor_search.cjs"),verify=require("./factor_exact.cjs"),fs=require("fs");
  const [K=8,W=8,N=2000,maxIterations=200,maxMs=5000]=process.argv.slice(2).map(Number);
  const out=exactContextSearch(T,verify,{K,W,N,maxIterations,maxMs});
  console.log(JSON.stringify(out,null,2));
  if(out.certificate)fs.writeFileSync("d116-context-certificate.json",JSON.stringify(out.certificate,null,2));
}
