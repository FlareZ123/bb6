'use strict';
const fs=require('node:fs');
const path=require('node:path');
const {trace,ng,far}=require('./e4b16-replay.cjs');

function verify(b,inventory){
  const root=[8,25,11,b,17,13,11,25,4,25,25,25];
  const stack=[root], recipes=new Map(), counts={},mass={};
  for(const [p,w] of inventory){
    const k=p.join(',');
    if(recipes.has(k))throw Error('duplicate recipe '+k);
    recipes.set(k,w);
  }
  let max=0,leaves=0,splits=0;
  function accept(p,w){
    leaves++;
    counts[w[0]]=(counts[w[0]]||0)+1;
    mass[w[0]]=(mass[w[0]]||0)+25**p.filter(x=>x===25).length;
    if(w[0]==='halt'||w[0]==='last')max=Math.max(max,w[1]);
  }
  while(stack.length){
    const p=stack.pop(),w=trace(p,200),k=p.join(',');
    if(w[0]==='split'){
      splits++;
      if(p[w[1]]!==25)throw Error('split on assigned slot');
      for(let v=0;v<25;v++){const child=p.slice();child[w[1]]=v;stack.push(child)}
      continue;
    }
    if(w[0]!=='open'){accept(p,w);continue}
    const r=recipes.get(k);
    if(!r)throw Error('missing '+k);
    recipes.delete(k);
    if(r[0]==='ngram'){
      if(!ng(p,r[1],r[1],1,100000))throw Error('ngram '+k);
    }else if(r[0]==='far'){
      const [_,width,cap,mod,depth,rev]=r;
      const t=rev?p.map(v=>v>0&&v<25?1+((v-1)^1):v):p;
      if(!far(t,width,cap,mod,depth,300000))throw Error('far '+k);
    }else if(r[0]==='last'||r[0]==='halt'||r[0]==='ray'){
      const lim=r[0]==='ray'?r[2]+r[3]:r[1];
      const actual=trace(p,lim);
      if(JSON.stringify(actual)!==JSON.stringify(r))throw Error('trace '+k+' '+JSON.stringify([r,actual]));
    }else throw Error('unsupported recipe '+JSON.stringify(r));
    accept(p,r);
  }
  if(recipes.size)throw Error('unused recipes '+recipes.size);
  const total=Object.values(mass).reduce((a,b)=>a+b,0);
  if(leaves!==splits*24+1||total!==25**5)throw Error('partition');
  return {b,root,leaves,splits,counts,mass,total,weightedBound:max+6,unknown:0};
}
if(require.main===module){
  for(const b of process.argv.slice(2).map(Number)){
    const file=path.join(__dirname,'e4b'+b+'-witnesses.json');
    const inventory=b===0?[]:JSON.parse(fs.readFileSync(file,'utf8'));
    console.log(JSON.stringify(verify(b,inventory),null,2));
  }
}
module.exports={verify};
