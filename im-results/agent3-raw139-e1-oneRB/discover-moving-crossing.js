#!/usr/bin/env node
"use strict";
// Discovery only: finite crossing samples do not establish a uniform bound.
// Reuse Agent13's checked-history local scheduling and RPNI search.
// A success must pass the complete product inclusion and subsequent Lean replay.
const fs=require("fs"),path=require("path");
const shared=fs.readFileSync(path.join(__dirname,"../agent13-raw10-box33/discover_crossing_return.js"),"utf8");
const extract=(a,b)=>shared.slice(shared.indexOf("function "+a+"("),shared.indexOf("function "+b+"("));
const native=[7,17,11,21,14,22,24,16,3,7,18,8];
const table=native.map(x=>x===24?0:x+1),state=4,R=q=>q+6,L=q=>q;
const graph=Function("table","state","R","L",extract("local","checkPrefix")+";return graph")(table,state,R,L);
const learn=Function(extract("learn","product")+";return learn")();
const options={sampleSteps:250000,training:200,padding:128,iterations:1000,limit:32,cap:100000,depth:250,output:".tmp/moving",...JSON.parse(process.argv[2]||"{}")};
const {padding:pad}=options;
const norm=w=>w.replace(/0+$/,""),encode=x=>x.join(",");
function observe(){
  let tape=new Set(),q=0,h=0,n=0;
  function move(){let z=table[2*q+Number(tape.has(h))]-1;if(z<0)throw Error("hole at "+n);if(z&2)tape.add(h);else tape.delete(h);let old=h;h+=(z&1)?1:-1;q=z>>2;n++;return [Math.min(old,h),h>old?R(q):L(q)]}
  for(let i=0;i<71;i++)move();
  let root=h,seed="";for(let i=h+4;i<=Math.max(...tape);i++)seed+=Number(tape.has(i));
  if(root!==-5||q!==4||seed!=="10101001"||[...tape].some(p=>p<root)||[0,1,2,3].map(i=>Number(tape.has(root+i))).join("")!=="0110")throw Error("wrong entry");
  let S=[[]],ids=new Map([["",0]]),cross=new Map(),roots=0,start=null,fixed=null,max=0;
  function intern(x){let k=encode(x);if(!ids.has(k)){ids.set(k,S.length);S.push(x)}max=Math.max(max,x.length);return ids.get(k)}
  for(let i=0;i<options.sampleSteps;i++){
    let [b,z]=move();if(!cross.has(b))cross.set(b,[]);cross.get(b).push(z);
    if(h!==root-3||q!==4||[...tape].some(p=>p<h)||"0110"!==[0,1,2,3].map(k=>Number(tape.has(h+k))).join(""))continue;
    let f=Array.from({length:8},(_,j)=>cross.get(root-4+j)||[]);
    if(fixed!==null&&JSON.stringify(f)!==JSON.stringify(fixed))throw Error("changed fixed histories");fixed=f;
    if([...cross.keys()].some(p=>p<root-3))throw Error("left excursion");
    if([1,2,3].map(k=>Number(tape.has(root+k))).join("")!=="101")throw Error("changed output prefix");
    let id=intern(cross.get(root+3));if(start!==null&&id!==start)throw Error("changed start");start=id;
    for(let [b,v] of cross)if(b>=root+3)intern(v);
    roots++;root=h;cross.clear();
  }
  if(!roots)throw Error("no returns");
  return {S,seed,start,roots,max,fixed};
}
const obs=observe(),{G,E}=graph(obs.S);
console.log("observed",JSON.stringify({roots:obs.roots,histories:obs.S.length,edges:E.length,max:obs.max,seed:obs.seed,fixed:obs.fixed}));
function run(w){let s=[[obs.start,""]];for(let b of w+"0".repeat(pad)){let t=[];for(let [k,v] of s)for(let [j,z] of G[k][+b])t.push([j,v+z]);s=t;if(!s.length)return null;if(s.length>100000)throw Error("path cap")}let a=s.filter(x=>x[0]===0);if(!a.length)return null;let z=norm("101"+a[0][1]);if(a.some(x=>norm("101"+x[1])!==z))throw Error("inconsistent output");return z}
function drun(D,q,w){for(const b of w)q=D.T[q][+b];return q}
// Compute EXACT zero-pad acceptance for finite pair states, rather than simulate
// the 128 padding steps separately at each product node.
function finish(D){
  let k=D.T.length,N=G.length*k,rev=Array.from({length:N},()=>[]);
  for(let i=0;i<G.length;i++)for(let q=0;q<k;q++)for(let [j,b] of G[i][0])rev[j*k+D.T[q][b]].push(i*k+q);
  let good=new Set();for(let q=0;q<k;q++)if(D.A[q])good.add(q);
  for(let n=0;n<pad;n++){let next=new Set();for(let v of good)for(let x of rev[v])next.add(x);if(next.size===good.size&&[...next].every(x=>good.has(x))){good=next;break}good=next}
  return good;
}
function product(D,lim=options.limit,cap=options.cap){
  let k=D.T.length,good=finish(D);
  let Q=[[0,[obs.start*k+drun(D,0,"101")],""]],M=new Set([Q[0][0]+":"+encode(Q[0][1])]),bad=[];
  for(let i=0;i<Q.length;i++){
    let [q,s,w]=Q[i];if(D.A[q]&&!s.some(x=>good.has(x))){bad.push(w);if(bad.length>=lim)break}
    for(let b of [0,1]){
      let t=new Set();for(let x of s)for(let [j,c] of G[Math.floor(x/k)][b])t.add(j*k+D.T[x%k][c]);
      // First-occurrence order matches Lean List.eraseDups.
      let a=[...t],p=D.T[q][b],key=p+":"+encode(a);if(!M.has(key)){M.add(key);Q.push([p,a,w+b])}
    }
    if(Q.length>cap)return {cap:Q.length,bad};
  }
  return {bad,states:Q.length,cert:Q.map(([q,s])=>[q,s.map(x=>[Math.floor(x/k),x%k])])};
}
module.exports={obs,G,E,run,options};
if(require.main===module){
fs.mkdirSync(options.output,{recursive:true});
fs.writeFileSync(path.join(options.output,"graph.json"),JSON.stringify({options,obs,E}));
const P=new Set(),N=new Set();function add(set,w){for(let i=0;i<4;i++)set.add(norm(w)+"0".repeat(i))}
let w=obs.seed;
for(let i=0;i<options.training;i++){add(P,w);w=run(w);if(w===null)throw Error("training exhausted at "+i)}
for(let i=0;i<options.iterations;i++){
  let D=learn(P,N),v=product(D);
  console.log(i,JSON.stringify({dfa:D.T.length,positive:P.size,negative:N.size,states:v.states,cap:v.cap,bad:v.bad.slice(0,2)}));
  if(!v.bad.length&&!v.cap){
    const c={status:"candidate-only",options,table:native,crossings:obs.S,seed:obs.seed,start:obs.start,fixed:obs.fixed,edges:E,D,product:v.cert,iterations:i};
    fs.writeFileSync(path.join(options.output,"candidate.json"),JSON.stringify(c));console.log("CANDIDATE",D.T.length,v.states);process.exit(0)
  }
  if(!v.bad.length)throw Error("product cap");
  for(let w of v.bad){
    let u=norm(w),z=u,ok=true;
    for(let k=0;k<options.depth;k++){z=run(z);if(z===null){ok=false;break}if(P.has(z))break}
    if(!ok)add(N,u);else {add(P,u);let y=run(u);if(y!==null)add(P,y)}
  }
  if(i%20===0)fs.writeFileSync(path.join(options.output,"samples.json"),JSON.stringify({P:[...P],N:[...N]}));
}
throw Error("no inductive candidate; not a nonhalting claim");

}
