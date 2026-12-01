"use strict";
const {bitModel}=require("./exact_unary_transducer.cjs");
const U=require("./structural_guard.cjs");
function runGrammar(m,opts={},util){
 const {trim,minimize}=util;const k=opts.k??2,P=opts.P??4,cutG=opts.cutG??5,modG=opts.modG??2,cutX=opts.cutX??6,modX=opts.modX??6,rounds=opts.rounds??80,cap=opts.cap??1000000;
 const Z=4,O=5,E=3,gg=10,xx=100;
 const bump=(n,cap,mod)=>n<cap?n+1:cap+(n-cap+1)%mod;
 const classify=(n,cap,mod)=>n<cap?n:cap+(n-cap)%mod;
 const start=Array(k-1).fill(-1).join(",")+"|0";
 function push(c,t){let [h,p]=c.split("|");return h.split(",").slice(1).concat(t).slice(-(k-1)).join(",")+"|"+Math.min(P,+p+1)}
 let g=new Map();
 function add(c,t){let a=g.get(c);if(!a)g.set(c,a=new Set);let n=a.size;a.add(t);return a.size>n}
 function seed(w){let c=start;let h=w[0];add(c,h);c=push(c,h);for(let i=1;i<w.length;i+=2){for(let t of [gg+classify(w[i],cutG,modG),xx+classify(w[i+1],cutX,modX)]){add(c,t);c=push(c,t)}}add(c,E)}
 seed([0,1,14]);
 function parserStep(s,t){
  let [c,ph,n]=s;let e=[];
  if(ph===0){if(t!==0&&t!==1)throw Error("bad head "+t);e.push([c,t]);c=push(c,t);return {s:[c,1,0],e}}
  if(ph===1){if(t===Z)return {s:[c,1,bump(n,cutG,modG)],e};if(t===E&&n===0){e.push([c,E]);return {s:[c,3,0],e}}if(t===O&&n>0){e.push([c,gg+n]);c=push(c,gg+n);return {s:[c,2,1],e}}}
  if(ph===2){if(t===O)return {s:[c,2,bump(n,cutX,modX)],e};if(t===Z||t===E){e.push([c,xx+n]);c=push(c,xx+n);if(t===Z)return {s:[c,1,1],e};e.push([c,E]);return {s:[c,3,0],e}}}
  throw Error("noncanonical output: "+s+" "+t)
 }
 function advance(s,ts){let e=[];for(let t of ts){let r=parserStep(s,t);s=r.s;e.push(...r.e)}return {s,e}}
 function build(){
  let q=[],ids=new Map(),d=[];
  function get(s){let k=s.join(";");let i=ids.get(k);if(i===undefined){i=q.length;ids.set(k,i);q.push(s)}return i}
  get([start,0,0]);
  for(let i=0;i<q.length;i++){let s=q[i],t=new Map;let [c,ph,n]=s,ts=g.get(c)??new Set;
  function a(token,ns){t.set(token,get(ns))}
  if(ph===0){for(let h of [0,1])if(ts.has(h))a(h,[push(c,h),1,0]);}
  else if(ph===1){if(n===0&&ts.has(E))a(E,[start,3,0]);a(Z,[c,1,bump(n,cutG,modG)]);if(n>0&&ts.has(gg+n))a(O,[push(c,gg+n),2,1]);}
  else if(ph===2){a(O,[c,2,bump(n,cutX,modX)]);if(ts.has(xx+n)){let nc=push(c,xx+n);a(Z,[nc,1,1]);if(g.get(nc)?.has(E))a(E,[start,3,0]);}}
  d.push({accept:ph===3,t})
  }
  return minimize(trim(d))
 }
 function pass(d){
  let q=[],ix=new Map(),rev=[],edges=[];
  function get(i,s,o,parent,t){let k=i+"/"+m.key(s)+"/"+o.join(";");let j=ix.get(k);if(j===undefined){j=q.length;ix.set(k,j);q.push({i,s,o,parent,t});rev.push([])}return j}
  let ac=get(-1,{z:2},[start,3,0],-1,-1);
  for(let [h,j] of d[0].t)for(let s of m.init(h))get(j,s,[start,0,0],-1,h);
  function input(k,t,suf=[]){let a=[t];while(k>=0){a.push(q[k].t);k=q[k].parent}return a.reverse().concat(suf)}
  let suffix=new Map,rr=d.map(()=>[]),sq=[];for(let i=0;i<d.length;i++){if(d[i].accept){suffix.set(i,[]);sq.push(i)}for(let [t,j] of d[i].t)rr[j].push([i,t])}
  for(let k=0;k<sq.length;k++)for(let [i,t] of rr[sq[k]])if(!suffix.has(i)){suffix.set(i,[t,...suffix.get(sq[k])]);sq.push(i)}
  for(let i=1;i<q.length;i++){
   if(q.length>cap||edges.length>cap*10)return {cap:q.length,edges:edges.length};
   let a=q[i];for(let [t,j] of d[a.i].t){let r=m.step(a.s,t);if(r.bad)return {bad:r.bad,w:input(i,t,suffix.get(j)),nodes:q.length};
   for(let b of r.out){let o=advance(a.o,b.e);let l=b.s.z===2?ac:get(j,b.s,o.s,i,t);if(l===ac&&o.s[1]!==3)throw Error("not ended");
   if(l===ac&&!d[j].accept)throw Error("ended early");let id=edges.length;edges.push({from:i,e:o.e});rev[l].push(id)}
   }
  }
  let live=new Set([ac]),stack=[ac],newEdges=0;
  for(let i=0;i<stack.length;i++)for(let id of rev[stack[i]]){let a=edges[id];if(!live.has(a.from)){live.add(a.from);stack.push(a.from)}for(let [c,t] of a.e)if(add(c,t))newEdges++}
  return {nodes:q.length,edges:edges.length,live:live.size,newEdges}
 }
 let hist=[];for(let i=0;i<rounds;i++){let d=build();let r=pass(d);hist.push({round:i+1,states:d.length,...r,grams:[...g.values()].reduce((s,a)=>s+a.size,0)});if(!r.newEdges)break}
 return {opts:{k,P,cutG,modG,cutX,modX},hist,grammar:[...g].map(([s,ts])=>[s,[...ts]])}
}
module.exports={runGrammar};
if(require.main===module){let [k=3,P=6,cutG=5,modG=2,cutX=6,modX=6,rounds=80,cap=1000000]=process.argv.slice(2).map(Number);let v=runGrammar(bitModel(),{k,P,cutG,modG,cutX,modX,rounds,cap},U);console.log(JSON.stringify({...v,grammar:v.hist.at(-1).newEdges===0?v.grammar:undefined,runBad:U.runs(v.hist.at(-1).w)},null,2))}