'use strict';
// Raw10 Box11 E0=4: parameterized exact integer B1 replay and finite invariant checks.
function trace(p,lim=200){
  let q=0,x=0,l=0n,r=0n,c=0;const hist=[],seen=[new Map(),new Map()];
  for(let n=0;n<=lim;n++){
    for(const side of [0,1]){
      const near=side?r:l,far=side?l:r,key=q+":"+c+":"+near;
      for(const i of seen[side].get(key)||[]){
        const [px,pl,pr]=hist[i];if(side?x<px:x>px)continue;
        let ext=0;for(let j=i;j<n;j++)ext=Math.max(ext,side?px-hist[j][0]:hist[j][0]-px);
        if(((far^(side?pl:pr))&((1n<<BigInt(ext))-1n))===0n)return ["ray",side,i,n-i,ext];
      }
      if(!seen[side].has(key))seen[side].set(key,[]);seen[side].get(key).push(n);
    }
    const v=p[2*q+c];if(v===0)return ["halt",n];
    if(v===25){if(p.filter(x=>x===25).length===1){if(p.includes(0))throw Error("last-hole has another halt");return ["last",n]}return ["split",2*q+c,n]}
    if(n===lim)break;
    hist.push([x,l,r]);const w=v-1;q=w>>2;const z=BigInt((w>>1)&1);
    if(w&1){l=l*2n+z;c=Number(r&1n);r>>=1n;x++}else{r=r*2n+z;c=Number(l&1n);l>>=1n;x--}
  }
  return ["open",lim];
}

function ng(p,kL,kR,m=1,cap=10000){
  const L=2**kL,R=2**kR,grams=[new Set(),new Set()],seen=new Set([0]),queue=[0],wait=[new Map(),new Map()];
  if(12*m*L*R>Number.MAX_SAFE_INTEGER)throw Error("unsafe integer key");
  for(let h=0;h<m;h++){grams[0].add(h*2*L);grams[1].add(h*2*R)}
  const enc=(q,c,l,r,h)=>(((q*2+c)*m+h)*L+l)*R+r;
  function decode(z){return [Math.floor(z/(L*R*m)),Math.floor(z/(L*R))%m,Math.floor(z/R)%L,z%R]}
  function add(s){if(!seen.has(s)){seen.add(s);queue.push(s)}}
  function push(side,g){if(grams[side].has(g))return;grams[side].add(g);const a=wait[side].get(g);if(a){for(const z of a)add(z);wait[side].delete(g)}}
  function req(side,g,s){if(grams[side].has(g))add(s);else{if(!wait[side].has(g))wait[side].set(g,new Set());wait[side].get(g).add(s)}}
  function row(z,write,require){
    const [j,h,l,r]=decode(z),v=p[j];if(v===0||v===25)return false;
    const w=v-1,q=w>>2,b=(w>>1)&1;
    if(w&1){const g=2*l+b,h2=(h+1)%m;write(0,g+h2*2*L);for(let a=0;a<2;a++)require(1,r+a*R+h*2*R,enc(q,r%2,g%L,Math.floor(r/2)+a*R/2,h2))}
    else{const g=2*r+b,h2=(h+m-1)%m;write(1,g+h2*2*R);for(let a=0;a<2;a++)require(0,l+a*L+h*2*L,enc(q,l%2,Math.floor(l/2)+a*L/2,g%R,h2))}
    return true;
  }
  for(let i=0;i<queue.length;i++){if(queue.length>cap)return null;if(!row(queue[i],push,req))return null}
  // Check the final invariant independently of the saturation event order.
  if(!seen.has(0))throw Error("missing blank");
  for(let h=0;h<m;h++)if(!grams[0].has(h*2*L)||!grams[1].has(h*2*R))throw Error("missing blank suffix");
  for(const z of seen){
    if(!row(z,(s,g)=>{if(!grams[s].has(g))throw Error("gram not closed")},(s,g,t)=>{if(grams[s].has(g)&&!seen.has(t))throw Error("context not closed")}))throw Error("undefined row");
  }
  return [seen.size,grams[0].size,grams[1].size];
}

function far(p,w,cap,mod,runs,limit=70000){
  const A=2**w,left=[[]],lids=new Map([["",0]]),delta=[new Map()],pred=[[]],pend=[[]],
    nodes=[["T"]],ids=new Map([["T",0]]),edges=[new Set()],copier=[new Set()],event=[],cache=new Map();
  function node(k){const key=k.join(",");if(ids.has(key))return ids.get(key);const n=nodes.length;ids.set(key,n);nodes.push(k);edges.push(new Set());copier.push(new Set());return n}
  function ctrl(l,q,d){return node(["c",l,q,d])}
  function add(s,a,t){const z=a+":"+t;if(!edges[s].has(z)){edges[s].add(z);event.push([s,a,t])}}
  function cp(q,v){if(!copier[v].has(q)){copier[v].add(q);for(const z of edges[v]){const [a,t]=z.split(":").map(Number);add(q,a,t)}}}
  function apply(l,b,q,w,v){const s=ctrl(l,q,0),x=node(["x",s,b]);add(x,w,v);add(s,b,x)}
  function push(l,a){
    if(delta[l].has(a))return delta[l].get(a);const xs=left[l];
    let ys;if(!xs.length&&a===0)ys=[];else if(xs.length&&xs[0][0]===a)ys=[[a,Math.min(cap,xs[0][1]+1),(xs[0][2]+1)%mod],...xs.slice(1)];else ys=[[a,1,1%mod],...xs.slice(0,runs-1)];
    const k=ys.join(";");let j=lids.get(k);
    if(j===undefined){j=left.length;lids.set(k,j);left.push(ys);delta.push(new Map());pred.push([]);pend.push([])}
    delta[l].set(a,j);pred[j].push([l,a]);for(const [q,w,v] of pend[j])apply(l,a,q,w,v);return j
  }
  function macro(q,d,a){
    const key=[q,d,a].join(",");if(cache.has(key))return cache.get(key);let h=d?0:w-1;const seen=new Set();
    while(h>=0&&h<w){
      const k=(q*w+h)*A+a;if(seen.has(k)){cache.set(key,null);return null}seen.add(k);
      const v=p[2*q+((a>>h)&1)];if(v===0||v===25){cache.set(key,null);return null}
      const t=v-1;q=t>>2;d=t&1;a=(a&~(1<<h))|(((t>>1)&1)<<h);h+=d?1:-1;
    }
    const ret=[q,d,a];cache.set(key,ret);return ret;
  }
  push(0,0);add(0,0,0);const start=ctrl(0,0,1);cp(start,0);
  for(let i=0;i<event.length;i++){
    if(event.length>limit||nodes.length>50000)return null;
    const [s,a,v]=event[i];for(const q of copier[s])add(q,a,v);const k=nodes[s];if(k[0]!=="c")continue;
    const [_,l,q,d]=k,m=macro(q,d,a);if(!m)return null;const [q2,d2,wr]=m;
    if(d2)cp(ctrl(push(l,wr),q2,1),v);else{pend[l].push([q2,wr,v]);for(const [l0,b] of pred[l])apply(l0,b,q2,wr,v)}
  }
  const zero=new Set([0]);let change=true;
  while(change){change=false;for(let s=0;s<edges.length;s++)if(!zero.has(s))for(const z of edges[s]){const [a,t]=z.split(":").map(Number);if(a===0&&zero.has(t)){zero.add(s);change=true;break}}}
  // Directly check the finite closure conditions, without calling the producer.
  if(delta[0].get(0)!==0||!zero.has(start)||!edges[0].has("0:0"))throw Error("FAR blank");
  for(const s of zero)if(!Array.from(edges[s]).some(z=>{const [a,t]=z.split(":").map(Number);return a===0&&zero.has(t)}))throw Error("FAR zero extension");
  for(let l=0;l<delta.length;l++)for(const [a,t] of delta[l])if(!pred[t].some(([u,b])=>u===l&&b===a))throw Error("FAR predecessor");
  for(let s=0;s<nodes.length;s++){
    const k=nodes[s];if(k[0]!=="c")continue;const [_,l,q,d]=k;
    for(const z of edges[s]){
      const [a,v]=z.split(":").map(Number),m=macro(q,d,a);if(!m)throw Error("FAR undefined macro");
      const [q2,d2,b]=m;
      if(d2){const l2=delta[l].get(b),t=ids.get(["c",l2,q2,1].join(","));if(t===undefined)throw Error("FAR missing push");
        if(zero.has(v)&&!zero.has(t))throw Error("FAR copy zero");
        for(const e of edges[v])if(!edges[t].has(e))throw Error("FAR copy edge");
      }else for(const [l0,b0] of pred[l]){const t=ids.get(["c",l0,q2,0].join(",")),u=ids.get(["x",t,b0].join(","));if(t===undefined||u===undefined||!edges[t].has(b0+":"+u)||!edges[u].has(b+":"+v))throw Error("FAR pop closure")}
    }
  }
  return [left.length,nodes.length,event.length,zero.size];
}

function main(b=16){
  const root=[8,25,11,b,17,13,11,25,4,25,25,25],stack=[root],counts={},mass={},recipes={},hard=[],detail=[],witnesses=[];let max=0;
  const bump=(o,k,n=1)=>o[k]=(o[k]||0)+n;
  function accept(p,t,w,recipe){const n=25**p.filter(x=>x===25).length;bump(recipes,t);bump(mass,t,n);if(w&&(w[0]==="halt"||w[0]==="last"))max=Math.max(max,w[1]);if(recipe)witnesses.push([p,recipe])}
  function traceRecipe(p,w){if(w[0]==="last")return ["last",p.indexOf(25),w[1]];if(w[0]==="ray")return ["ray",w[1],w[2],w[3],w[4]];if(w[0]==="halt")return ["halt",w[1]];throw Error("unsupported trace recipe")}
  while(stack.length){
    const p=stack.pop(),w=trace(p),t=w[0];bump(counts,t);
    if(t==="split"){if(p[w[1]]!==25)throw Error("bad split");for(let i=0;i<25;i++){const z=p.slice();z[w[1]]=i;stack.push(z)}}
    else if(t==="open")hard.push(p);else accept(p,t,w)
  }
  const remaining=[];
  for(const p of hard){let hit=false;for(let k=2;k<=12;k++){const a=ng(p,k,k);if(a){accept(p,"ng"+k,null,["ngram",k]);hit=true;break}}if(!hit)remaining.push(p)}
  const unresolved=[];
  for(const p of remaining){
    let w=trace(p,3000);
    if(w[0]==="ray"||w[0]==="last"||w[0]==="halt"){accept(p,"late-"+w[0],w,traceRecipe(p,w));detail.push({p,w});continue}
    let hit=null;
    for(const [l,r,m,cap] of [[14,14,1,100000],[9,8,1,30000],[3,3,2,60000]]){
      const a=ng(p,l,r,m,cap);if(a){hit={p,ng:[l,r,m],a};break}
    }
    if(hit){accept(p,"special-ng",null,["ngramx",hit.ng[0],hit.ng[1],hit.ng[2]]);detail.push(hit);continue}
    for(const [c,m,r] of [[2,1,2],[2,4,2],[2,2,3]]){const a=far(p,2,c,m,r);if(a){hit={p,far:[2,c,m,r],a};break}}
    if(hit){accept(p,"block-far",null,["far",2,hit.far[1],hit.far[2],hit.far[3],false]);detail.push(hit);continue}
    w=trace(p,5000);if(w[0]==="ray"||w[0]==="last"||w[0]==="halt"){accept(p,"late-"+w[0],w,traceRecipe(p,w));detail.push({p,w});continue}
    unresolved.push(p)
  }
  const covered=Object.values(mass).reduce((a,b)=>a+b,0),unknown=unresolved.reduce((s,p)=>s+25**p.filter(x=>x===25).length,0);
  if(covered+unknown!==25**5)throw Error("partition mass");
  if(counts.split*24+1!==Object.values(counts).reduce((a,b)=>a+b,0)-counts.split)throw Error("partition size");
  return {root,counts,recipes,mass,covered,unknown,unresolved,maxOrdinaryBeforeHaltQuery:max,weightedBound:max+6,detail,witnesses};
}
if(require.main===module){
  const b=Number(process.argv[2]||16);
  const r=main(b);
  const witnessCounts={};for(const [,w] of r.witnesses)witnessCounts[w[0]]=(witnessCounts[w[0]]||0)+1;
  const stats={...r,branch:b,ordinaryBound:r.maxOrdinaryBeforeHaltQuery+1,
    unresolvedCount:r.unresolved.length,detailCount:r.detail.length,witnessCount:r.witnesses.length,witnessCounts};
  delete stats.unresolved;
  delete stats.detail;
  delete stats.witnesses;
  const fs=require("fs"),path=require("path");
  fs.writeFileSync(path.join(__dirname,`e4b${b}-replay-stats.json`),JSON.stringify(stats,null,2)+"\n");
  fs.writeFileSync(path.join(__dirname,`e4b${b}-unresolved.json`),JSON.stringify(r.unresolved)+"\n");
  fs.writeFileSync(path.join(__dirname,`e4b${b}-witnesses.json`),JSON.stringify(r.witnesses)+"\n");
  console.log(JSON.stringify(stats,null,2));
}
module.exports={trace,ng,far,main};
