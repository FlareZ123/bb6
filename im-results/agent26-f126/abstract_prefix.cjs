"use strict";
const {createModel}=require("./abstract_regular.cjs");
function prefixSearch(model,k=2,P=6,nodeCap=200000,edgeCap=3000000,rounds=60){
 const m=model,{BASE,S,E}=m,mod=BASE**(k-1),start=Array(k-1).fill(S).reduce((a,t)=>a*BASE+t,0),push=(s,t)=>Math.min(P,Math.floor(s/mod)+1)*mod+((s%mod)*BASE+t)%mod;
 let grams=new Map;
 function add(s,t){let a=grams.get(s);if(!a)grams.set(s,a=new Set);let n=a.size;a.add(t);return a.size>n}
 function seed(w){let s=start;for(let t of w){add(s,t);s=push(s,t)}}
 seed(m.word([20,1,14]));
 function pass(){
  let nodes=[],ix=new Map(),rev=[],edgeCount=0,q=0;
  let live=new Set,back=new Map;
  for(let [s,ts] of grams)for(let t of ts){if(t===E){live.add(s);continue}let ns=push(s,t);if(!back.has(ns))back.set(ns,[]);back.get(ns).push(s)}
  let lq=[...live];for(let j=0;j<lq.length;j++)for(let p of back.get(lq[j])||[])if(!live.has(p)){live.add(p);lq.push(p)}
  const get=(i,o,s)=>{let key=i+"/"+o+"/"+m.key(s);let j=ix.get(key);if(j===undefined){j=nodes.length;ix.set(key,j);nodes.push({i,o,s});rev.push([])}return j};
  let ac=get(-1,-1,{z:2}),initial=[];
  for(let h of grams.get(start)||[]){if(h>1)continue;let i=push(start,h);if(live.has(i))for(let s of m.init(h))initial.push(get(i,start,s))}
  function next(a,t){let ni=push(a.i,t);if(t!==E&&!live.has(ni))return {out:[]};let r=m.step(a.s,t),out=[];
   for(let b of r.out){let o=a.o;for(let tok of b.e)o=push(o,tok);let j=b.s.z===2?ac:get(ni,o,b.s);out.push({j,e:b.e})}return {bad:r.bad,out}}
  for(q=1;q<nodes.length;q++){
   if(nodes.length>nodeCap||edgeCount>edgeCap)return {cap:true,nodes:nodes.length,edges:edgeCount};
   let a=nodes[q];if(a.s.z===1&&a.i===a.o&&live.has(a.i)){rev[ac].push(q);edgeCount++;continue}
   for(let t of grams.get(a.i)||[]){let r=next(a,t);if(r.bad){let p=q,path=[t];while(!initial.includes(p)&&rev[p].length){let v=rev[p][0];path.push(nodes[p].i%BASE);p=v;if(path.length>100)break}path.push(nodes[p].i%BASE);return {bad:r.bad,path:path.reverse(),nodes:nodes.length,edges:edgeCount}}for(let b of r.out){rev[b.j].push(q);edgeCount++}}
  }
  let seen=new Set([ac]),stack=[ac];for(let j=0;j<stack.length;j++)for(let p of rev[stack[j]])if(!seen.has(p)){seen.add(p);stack.push(p)}
  let newGrams=new Map;function record(s,t){let a=newGrams.get(s);if(!a)newGrams.set(s,a=new Set);a.add(t)}
  for(let j of seen){if(j===ac)continue;let a=nodes[j];if(a.s.z===1&&a.i===a.o&&live.has(a.i))continue;for(let t of grams.get(a.i)||[]){for(let b of next(a,t).out)if(seen.has(b.j)){let o=a.o;for(let tok of b.e){record(o,tok);o=push(o,tok)}}}}
  let newEdges=0;for(let [s,ts] of newGrams)for(let t of ts)if(add(s,t))newEdges++;
  return {nodes:nodes.length,edges:edgeCount,live:seen.size,newEdges}
 }
 let hist=[];for(let i=0;i<rounds;i++){let x=pass();hist.push({...x,grams:[...grams.values()].reduce((s,a)=>s+a.size,0)});if(!x.newEdges)break}
 return {K:m.K,M:m.M,k,P,hist,grammar:[...grams].map(([s,ts])=>[s,[...ts]])}
}
module.exports={prefixSearch};
if(require.main===module){let [K=12,M=6,k=2,P=8,n=200000,e=3000000,r=50]=process.argv.slice(2).map(Number);let v=prefixSearch(createModel(K,M),k,P,n,e,r);console.log(JSON.stringify({...v,grammar:v.hist.at(-1).newEdges===0?v.grammar:undefined},null,2))}
