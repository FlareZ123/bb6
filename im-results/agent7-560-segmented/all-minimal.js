// Exhaust and compose every shortest prepared halting path.
"use strict";
const {nextOddClass:F}=require("./affine");
function classes(tail){
 const out=[];
 function rec(M,r){
   let q;
   try{q=F(M,r,tail);}catch(e){
     if(M>=64n)throw e;rec(M*2n,r);rec(M*2n,r+M);return;
   }
   if(!q.halt&&!q.sink&&(!q.a||q.a[0]<M||q.a[0]+q.a[1]<M+r))throw Error("nonmonotone");
   out.push({M,r,q});
 }
 rec(4n,1n);rec(4n,3n);return out;
}
function shortest(){
 let Q=[{tail:[],depth:0}],seen=new Map([["",0]]),edges=new Map(),halts=new Map(),D=Infinity;
 for(let i=0;i<Q.length;i++){
   const {tail,depth}=Q[i],key=tail.join(",");
   if(depth>=D)break;
   let es=[];
   for(const e of classes(tail)){
     const {q}=e;
     if(q.halt){D=depth+1;if(!halts.has(key))halts.set(key,[]);halts.get(key).push(e);continue}
     if(!q.a)continue;
     let k=q.tail.join(",");
     if(!seen.has(k)){seen.set(k,depth+1);Q.push({tail:q.tail,depth:depth+1})}
     if(seen.get(k)===depth+1)es.push({...e,k});
   }
   edges.set(key,es);
 }
 if(!Number.isFinite(D))throw Error("no terminal");
 let live=new Set(halts.keys()),layers=[live];
 for(let d=D-2;d>=0;d--){
   const tmp=new Set();
   for(const {tail,depth} of Q){
     if(depth!==d)continue;
     const key=tail.join(",");
     if((edges.get(key)??[]).some(e=>live.has(e.k)))tmp.add(key);
   }
   layers.unshift(tmp);live=tmp;
 }
 let paths=[];
 function dfs(k,d,path){
   if(d===D-1){for(const e of halts.get(k)??[])paths.push([...path,e]);return;}
   for(const e of edges.get(k)??[])if(layers[d+1].has(e.k))dfs(e.k,d+1,[...path,e]);
 }
 dfs("",0,[]);
 let rays=[];
 for(const path of paths){
   let A=2n,B=1n,a=2n,b=1n,ok=true;
   for(const {M,r,q} of path){
     let t;
     for(let j=0n;j<M;j++)if((a*j+b)%M===r){t=j;break}
     if(t===undefined){ok=false;break}
     let P=1n;while(a*P%M!==0n)P*=2n;
     B+=A*t;A*=P;b+=a*t;a*=P;
     if(q.halt)break;
     if(a%M||(b-r)%M)throw Error("bad refinement");
     b=q.a[0]*((b-r)/M)+q.a[1];a=q.a[0]*(a/M);
   }
   if(!ok)continue;
   if(B<65n||B>=A)throw Error("ray representative outside domain");
   // Verify even k=0 is covered by every uniform rule. Then k>=0
   // is exactly the positive prepared inputs in this residue class.
   a=A;b=B;
   for(const {M,r,q} of path){
     if(a%M||b%M!==r||(b-r)/M<1n)throw Error("invalid final ray");
     if(q.halt)break;
     b=q.a[0]*((b-r)/M)+q.a[1];a=q.a[0]*(a/M);
   }
   rays.push({modulus:A,residue:B});
 }
 return {depth:D,paths:paths.length,rays,states:Q.length};
}
if(require.main===module)console.log(JSON.stringify(shortest(),(_,x)=>typeof x==="bigint"?x.toString():x,2));
module.exports={shortest};
