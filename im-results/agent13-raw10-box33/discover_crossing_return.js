#!/usr/bin/env node
"use strict";
/*
 * Discover a bounded crossing-history return relation and a regular invariant
 * for a stationary root of a six-state two-symbol TM. This is discovery only:
 * successful relation edges must be replayed as genuine stream excursions in
 * Lean, and the finite language certificate must be kernel checked.
 *
 * Input: JSON object with table (Box17 encoding), entry (raw moves to root),
 * prefix (complete right word including scanned bit), head (absolute root
 * position), state (0..5), leftDepth (cells known blank to the left),
 * optional sampleSteps, training, padding.
 *
 * Default = Raw10 Box33 D18V22 m2. The scanner does not posit that all future
 * crossings fit the sample: exact language inclusion and local excursion
 * proofs, not empirical crossing bounds, establish the conclusion.
 */
const fs=require("fs");
const opt=process.argv[2]?JSON.parse(fs.readFileSync(process.argv[2],"utf8")):{
  table:[8,9,11,20,1,13,18,11,22,0,4,24],
  entry:20,prefix:"0010",head:0,state:0,leftDepth:2,
  sampleSteps:2000000,training:2000,padding:8
};
const {table,entry,prefix,head,state,leftDepth}=opt;
const pad=opt.padding??8;
const norm=w=>w.replace(/0+$/,"");
const R=q=>q+6,L=q=>q;
const encode=x=>x.join(",");
function observe() {
  let a=new Set(),h=0,q=0,steps=0;
  function move() {
    let z=table[2*q+Number(a.has(h))]-1;
    if(z<0)throw Error("halting transition at step "+steps);
    if(z&2)a.add(h);else a.delete(h);
    let old=h;h+=(z&1)?1:-1;q=z>>2;steps++;
    return [Math.min(old,h),h>old?R(q):L(q)];
  }
  function root() {
    if(h!==head||q!==state)return false;
    for(let p of a)if(p<head)return false;
    for(let i=0;i<prefix.length;i++)
      if(Number(a.has(head+i))!==Number(prefix[i]))return false;
    return true;
  }
  for(let i=0;i<entry;i++)move();
  if(!root())throw Error("specified entry is not root");
  let seed="";for(let i=head+prefix.length;i<=Math.max(head,...a);i++)seed+=Number(a.has(i));
  let cross=new Map(),S=[[]],ids=new Map([["",0]]),roots=0,initial=null,max=0;
  function intern(x) {
    let k=encode(x);if(!ids.has(k)){ids.set(k,S.length);S.push(x);}
    max=Math.max(max,x.length);
    return ids.get(k);
  }
  for(let i=0;i<(opt.sampleSteps??2000000);i++) {
    let [b,z]=move(),v=cross.get(b)||[];
    v.push(z);cross.set(b,v);
    if(root()) {
      if([...cross.keys()].some(k=>k<head-leftDepth))throw Error("crossing outside specified left-depth");
      if(initial===null){
        initial=[];
        for(let b=head-leftDepth-1;b<head+prefix.length;b++)initial.push(intern(cross.get(b)||[]));
      }
      for(let v of cross.values())intern(v);
      roots++;cross.clear();
    }
  }
  if(!roots)throw Error("no complete returns");
  return {S,initial,seed:norm(seed),roots,max};
}
function local(S,l,r,inp,kind) {
  let p=0,j=0,a=inp,q=state;
  function read(side) {
    if(side===0){let z=l[p++];return z>=6?z-6:-1;}
    let z=r[j++];return z<6?z:-1;
  }
  if(kind<0){if(!r.length)return !l.length?inp:null;q=read(1);}
  else if(kind>0){if(!l.length)return !r.length?inp:null;q=read(0);}
  while(q>=0) {
    if(kind===0&&p===l.length&&j===r.length)return q===state?a:null;
    let z=table[2*q+a]-1;if(z<0)return null;
    a=(z>>1)&1;let d=z&1,v=d?r[j++]:l[p++];
    if(v!==(d?R(z>>2):L(z>>2)))return null;
    if(p===l.length&&j===r.length&&kind!==0)return a;
    q=read(d);
  }
  return null;
}
function graph(S) {
  let E=[],G=Array.from({length:S.length},()=>[[],[]]);
  for(let l=0;l<S.length;l++)for(let r=0;r<S.length;r++)for(let b=0;b<2;b++) {
    let z=local(S,S[l],S[r],b,1);
    if(z!==null){E.push([l,r,b,z]);G[l][b].push([r,z]);}
  }
  return {E,G};
}
function checkPrefix(obs) {
  const {S,initial}=obs;
  if(initial[0]!==0)throw Error("left exterior boundary is nonempty");
  for(let i=0;i<initial.length-1;i++){
    let cell=i+head-leftDepth;
    let b=cell<head?0:Number(prefix[cell-head]);
    let kind=cell<head?-1:cell===head?0:1;
    if(local(S,S[initial[i]],S[initial[i+1]],b,kind)!==b)
      throw Error("root fixed-prefix local replay failed at cell "+cell);
  }
  return initial[initial.length-1];
}
function runT(G,start,w) {
  let s=[[start,""]];
  for(let b of w+"0".repeat(pad)){
    let t=[];
    for(let [k,v] of s)for(let [j,z] of G[k][+b])t.push([j,v+z]);
    s=t;if(!s.length)return null;
  }
  let a=s.filter(x=>x[0]===0);
  if(!a.length)return null;
  let z=norm(a[0][1]);
  if(a.some(x=>norm(x[1])!==z))throw Error("incompatible return outputs");
  return z;
}
function learn(P,N) {
  let T=[[-1,-1]],A=[0];
  for(let [set,v] of [[P,1],[N,-1]])for(let w of set){
    let i=0;
    for(let c of w){let b=+c;if(T[i][b]<0){T[i][b]=T.length;T.push([-1,-1]);A.push(0);}i=T[i][b];}
    if(A[i]===-v)throw Error("conflicting sample "+w);A[i]=v;
  }
  let parent=T.map((_,i)=>i),find=i=>{while(parent[i]!==i)i=parent[i];return i;};
  let red=[0];
  function merge(x,y) {
    let changes=[],todo=[[x,y]];
    while(todo.length){
      let [a,b]=todo.pop();a=find(a);b=find(b);if(a===b)continue;
      if(A[a]*A[b]===-1){for(let i=changes.length-1;i>=0;i--){let [o,k,v]=changes[i];o[k]=v;}return false;}
      changes.push([parent,b,parent[b]]);parent[b]=a;
      if(!A[a]&&A[b]){changes.push([A,a,A[a]]);A[a]=A[b];}
      for(let k=0;k<2;k++){if(T[b][k]<0)continue;if(T[a][k]<0){changes.push([T[a],k,T[a][k]]);T[a][k]=T[b][k];}else todo.push([T[a][k],T[b][k]]);}
    }
    return true;
  }
  for(;;){
    let blue=[];
    for(let i of red)for(let j of T[find(i)])if(j>=0&&!red.includes(find(j))&&!blue.includes(find(j)))blue.push(find(j));
    if(!blue.length)break;
    let b=blue[0],ok=false;
    for(let r of red)if(merge(r,b)){ok=true;break;}
    if(!ok)red.push(b);
  }
  let order=[find(0)],m=new Map([[find(0),0]]),D={T:[],A:[]};
  for(let i=0;i<order.length;i++){
    let k=order[i];D.A.push(k>=0&&A[k]===1);
    D.T.push((k<0?[-1,-1]:T[k]).map(j=>{let z=j<0?-1:find(j);if(!m.has(z)){m.set(z,order.length);order.push(z);}return m.get(z);}));
  }
  return D;
}
function product(D,G,start,lim=40) {
  function step(s,b){let z=[];for(let [k,q] of s)for(let [j,v] of G[k][b])z.push([j,D.T[q][v]]);return z;}
  const initial=[0,[[start,0]]];
  let ss=[[...initial,""]],M=new Set([JSON.stringify(initial)]),bad=[];
  for(let i=0;i<ss.length;i++){
    let [q,s,w]=ss[i];
    if(D.A[q]){
      let z=s;for(let p=0;p<pad;p++)z=step(z,0);
      if(!z.some(([k,j])=>k===0&&D.A[j])){bad.push(w);if(bad.length>=lim)break;}
    }
    for(let b of [0,1]){
      let v=[D.T[q][b],step(s,b)],k=JSON.stringify(v);
      if(!M.has(k)){M.add(k);ss.push([...v,w+b]);}
    }
    if(ss.length>100000)throw Error("product too large; no certificate");
  }
  return {bad,cert:ss.map(([q,s])=>[q,s])};
}
const obs=observe(),start=checkPrefix(obs),{E,G}=graph(obs.S);
const P=new Set(),N=new Set();
function add(set,w){for(let i=0;i<=3;i++)set.add(norm(w)+"0".repeat(i));}
let w=obs.seed;
for(let i=0;i<(opt.training??2000);i++){
  add(P,w);w=runT(G,start,w);
  if(w===null)throw Error("sampled crossing graph cannot replay root orbit");
}
for(let i=0;i<500;i++){
  let D=learn(P,N),v=product(D,G,start);
  if(!v.bad.length){
    console.log(JSON.stringify({status:"candidate-only",options:opt,crossings:obs.S,fixedBoundaryIDs:obs.initial,seed:obs.seed,rootsSampled:obs.roots,maxCrossingsSampled:obs.max,edges:E,start,D,product:v.cert,iterations:i},null,2));process.exit(0);
  }
  for(let w of v.bad){
    let u=norm(w),z=u,ok=true;
    for(let k=0;k<5000;k++){z=runT(G,start,z);if(z===null){ok=false;break;}if(P.has(z))break;}
    if(!ok)add(N,u);else {add(P,u);let y=runT(G,start,u);if(y!==null)add(P,y);}
  }
}
throw Error("no inductive language found; no proof");
