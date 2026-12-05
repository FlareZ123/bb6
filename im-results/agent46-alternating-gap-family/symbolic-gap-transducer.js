"use strict";
// Exact symbolic copyless transport for arbitrary 3-run lengths and high gaps.
// A run atom on input denotes 3^(2+x); a high atom denotes 13+x.
// All output occurrences of variables are unique, in input order.
const std=require("./odd-rank.js"), ext=require("./odd-rank-extended.js");
const variants=std.variants.concat(ext.variants), extended=f=>ext.variants.includes(f);
const key=s=>JSON.stringify(s), same=(a,b)=>key(a)===key(b);
const init=(f,odd)=>extended(f)?[["A",1],+odd]:+odd;
const good=(f,s)=>extended(f)?s[0][0]==="copy":s===12;
function action(f,s,g){
  if(extended(f))return ext.action(f,s,g);
  if(g===null){const w=std.end(f,s);return w===null?[]:[[12,w]]}
  const z=std.action(f,s,g);return z===null?[]:[z];
}
function stable(f,s){
  const z=action(f,s,3);
  return z.length===1&&same(z[0][0],s)&&same(z[0][1],[3]);
}
function two(f,s){
  const out=[];
  for(const [t,u] of action(f,s,3))for(const [v,w] of action(f,t,3)){
    if(!stable(f,v))throw Error("nonstable third gap: "+f+" "+key(v));
    out.push([v,u.concat(w)]);
  }
  return out;
}
function high(f,s,g){
  // The all-natural guard/shift lemma is the source proof; this encodes it.
  return action(f,s,g).map(([t,w])=>{
    const loc=w.flatMap((x,i)=>x>=6?[i]:[]);
    if(loc.length!==1)throw Error("high gap not transported exactly once");
    const i=loc[0],shift=w[i]-g;
    if(shift< -7||shift>3)throw Error("high gap shift");
    return [t,w.map((x,j)=>i===j?{shift}:x)];
  });
}
function reachable(f,K){
  const Q=[],ids=new Map(),T=[],E=[],id=s=>{const k=key(s);if(!ids.has(k)){ids.set(k,Q.length);Q.push(s)}return ids.get(k)};
  const starts=[id(init(f,false)),id(init(f,true))];
  for(let i=0;i<Q.length;i++){
    E.push(action(f,Q[i],null).filter(([u])=>good(f,u)).map(([,w])=>w));
    T.push(Array.from({length:K},(_,g)=>action(f,Q[i],g).map(([s,w])=>[id(s),w])));
  }
  return {Q,init:starts,T,E};
}
function alphabet(f,K){
  const A=reachable(f,K),co=new Set();
  for(let i=0;i<A.E.length;i++)if(A.E[i].length)co.add(i);
  for(let n=-1;n!==co.size;){n=co.size;for(let i=0;i<A.T.length;i++)if(A.T[i].some(z=>z.some(([j])=>co.has(j))))co.add(i)}
  let edges=0,ends=0;
  for(let i=0;i<A.T.length;i++){
    A.T[i]=A.T[i].map(z=>co.has(i)?z.filter(([j])=>co.has(j)):[]);
    for(const z of A.T[i])for(const [,w] of z){edges++;if(w.some(g=>g<0||g>=K))throw Error("alphabet overflow")}
    for(const w of A.E[i]){ends++;if(w.some(g=>g<0||g>=K))throw Error("alphabet EOF overflow")}
  }
  return {...A,closure:{states:A.Q.length,co:co.size,edges,ends,K}};
}
function certify(f){
  // 0..13 includes every reachable guard and every high-input successor state.
  const A=reachable(f,14);let twoPaths=0,highPaths=0,oneNonstable=0;
  for(const s of A.Q){
    twoPaths+=two(f,s).length;
    oneNonstable+=action(f,s,3).filter(([u])=>!stable(f,u)).length;
    const h=high(f,s,13);highPaths+=h.length;
    // Diagnostics for the already established affine high-input guard lemma.
    for(const g of [14,20,100])if(!same(h,high(f,s,g)))throw Error("high affine guard mismatch");
  }
  return {variant:f,states:A.Q.length,twoPaths,highPaths,oneNonstable};
}
function inputMarks(T){
  const out=T.filter(a=>typeof a!=="number").map(a=>[a.kind,a.id]);
  if(new Set(out.map(x=>x[1])).size!==out.length)throw Error("duplicate input variable");
  return out;
}
function symbolic(f,T){
  const marks=inputMarks(T),ans=[];
  for(const odd of [false,true]){
    let paths=[[init(f,odd),odd?[]:[2,0]]];
    for(const a of T){
      const next=[];
      for(const [s,w] of paths){
        if(typeof a==="number"){
          if(!Number.isSafeInteger(a)||a<0)throw Error("bad literal");
          for(const [u,z] of action(f,s,a))next.push([u,w.concat(z)]);
        }else if(a.kind==="run"){
          for(const [u,z] of two(f,s))next.push([u,w.concat(z,{kind:"run",id:a.id,base:0})]);
        }else if(a.kind==="high"){
          for(const [u,z] of high(f,s,13))next.push([u,w.concat(z.map(x=>typeof x==="number"?x:{kind:"high",id:a.id,base:13+x.shift}))]);
        }else throw Error("bad atom");
      }
      paths=next;
    }
    for(const [s,w] of paths)for(const [u,z] of action(f,s,null))if(good(f,u)){
      const H=w.concat(z),out=H.filter(a=>typeof a!=="number").map(a=>[a.kind,a.id]);
      if(!same(marks,out))throw Error("lost, reordered or duplicated variable");
      ans.push({odd,atoms:H});
    }
  }
  return ans;
}
function expandRLE(T,value,input=false){
  const out=[];
  function push(g,n){g=BigInt(g);n=BigInt(n);if(g<0n||n<0n)throw Error("negative");if(n===0n)return;
    const p=out[out.length-1];if(p&&p[0]===g)p[1]+=n;else out.push([g,n]);
  }
  for(const a of T){
    if(typeof a==="number")push(a,1);
    else {
      const x=BigInt(value[a.id]);if(x<0n)throw Error("negative valuation");
      if(a.kind==="run")push(3,x+BigInt(input?2:a.base));
      else if(a.kind==="high")push(x+BigInt(input?13:a.base),1);
      else throw Error("bad atom");
    }
  }
  return out;
}
function expand(T,value,input=false){
  const out=[];
  for(const [g,n] of expandRLE(T,value,input)){
    if(g>100000n||n>100000n)throw Error("use expandRLE for huge valuation");
    for(let i=0;i<Number(n);i++)out.push(Number(g));
  }
  return out;
}
function direct(f,G){
  const out=[];
  for(const odd of [false,true]){
    let P=[[init(f,odd),odd?[]:[2,0]]];
    for(const g of G)P=P.flatMap(([s,w])=>action(f,s,g).map(([u,z])=>[u,w.concat(z)]));
    for(const [s,w] of P)for(const [u,z] of action(f,s,null))if(good(f,u))out.push({odd,G:w.concat(z)});
  }
  return out;
}
function test(){
  let seed=46;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
  const normalize=x=>[...new Set(x.map(key))].sort().join("|");
  const receipts=[];
  for(const f of variants){
    const c=certify(f);let tests=0,live=0,huge=0;
    for(let j=0;j<600;j++){
      const T=[],val={};let count=rand(14);
      for(let i=0;i<count;i++){
        const a=rand(8);
        if(a===6||a===7){const id="x"+i;T.push({kind:a===6?"run":"high",id});val[id]=rand(8)}
        else T.push(a);
      }
      const P=symbolic(f,T),G=expand(T,val,true);
      if(normalize(P.map(p=>({odd:p.odd,G:expand(p.atoms,val)})))!==normalize(direct(f,G)))throw Error("symbolic diagnostic mismatch");
      tests++;if(P.length)live++;
      const big=Object.fromEntries(Object.keys(val).map(k=>[k,10n**100n+BigInt(val[k])]));
      // Evaluation has constant cost per atom; no expansion of a huge run.
      for(const p of P){expandRLE(p.atoms,big);huge++}
    }
    const K=({ "0LC":5,"0LE":5,"1LC":6 })[f];
    receipts.push({...c,tests,live,huge,alphabet:K?alphabet(f,K).closure:null});
  }
  return receipts;
}
if(require.main===module)console.log(JSON.stringify(test(),null,2));
module.exports={variants,action,reachable,alphabet,certify,symbolic,expandRLE,expand,direct,test};
