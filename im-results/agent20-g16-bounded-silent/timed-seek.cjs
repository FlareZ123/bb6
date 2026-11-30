"use strict";
const lib=require("./bounded-silent.cjs");
function timedLib(lib,M) {
 M=BigInt(M); const nodes=[];
 function add(kind,a=0n) {
  a=BigInt(a);
  const n={kind,a,len:1n,flux:kind==="carry"?a+4n:kind==="add"?a:0n,p:lib.atom(M,kind,a)};
  nodes.push(n);return nodes.length-1;
 }
 function join(l,r){
  const u=nodes[l],v=nodes[r];
  nodes.push({l,r,len:u.len+v.len,flux:u.flux+v.flux,p:lib.join(u.p,v.p).p});
  return nodes.length-1;
 }
 function seek(id,x){
  x=BigInt(x);if(x<2n||x>M)throw Error("start outside domain");
  let t=0n,passive=0n,visits=0;
  while(true){
   visits++; const n=nodes[id],y=lib.lookup(n.p,x);
   if(y!==null)return {kind:"silent",t:t+n.len,x:y,passive:passive+x+n.flux-y,visits};
   if(n.kind!==undefined){
    if(n.kind!=="carry")return {kind:"outside",t,x,visits};
    const r=x+n.a-2n;
    if(r%2n!==0n)return {kind:"outside",t,x,visits};
    const y=r/2n+2n;
    if(y>M)return {kind:"outside",t,x,visits};
    return {kind:"carry",t,x:y,c:r/2n,passive,visits};
   }
   const u=nodes[n.l],z=lib.lookup(u.p,x);
   if(z===null){id=n.l;continue}
   t+=u.len;passive+=x+u.flux-z;x=z;id=n.r;
  }
 }
 return {nodes,add,join,seek};
}
function timedTests(lib){
 let seed=812762;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}let checks=0;
 for(let trial=0;trial<1000;trial++){
  const M=BigInt(2+rand(100)),T=timedLib(lib,M),w=[];let root;
  for(let i=0,n=1+rand(32);i<n;i++){
   const k=["quiet","add","carry"][rand(3)],a=BigInt(rand(70)),u=T.add(k,a);w.push([k,a]);root=i===0?u:T.join(root,u)
  }
  for(let x=2n;x<=M;x++){
   let y=x,t=0n,passive=0n,kind="silent",c;
   for(const [k,a] of w){
    if(k==="add"){y+=a;if(y>M){kind="outside";break}}
    else if(k==="carry"){const r=y+a-2n;if(r%2n===0n){const z=r/2n+2n;if(z>M){kind="outside";break}y=z;c=r/2n;kind="carry";break}
     const z=(r+9n)/2n;if(z>M){kind="outside";break}y=z;passive+=(r+3n)/2n}
    t++;
   }
   const q=T.seek(root,x);
   if(q.kind!==kind||q.t!==t||(kind!=="outside"&&(q.x!==y||q.passive!==passive))||(kind==="carry"&&q.c!==c))throw Error(`seek mismatch ${trial} ${x} ${kind} ${q.kind} ${t} ${q.t}`);
   checks++;
  }
 }
 const T=timedLib(lib,100n);let root=T.add("carry",4n);for(let i=0;i<4096;i++)root=T.join(root,root);
 const full=T.join(root,T.add("carry",5n)),q=T.seek(full,11n),r=T.seek(root,11n);
 const n=1n<<4096n;if(q.kind!=="carry"||q.t!==n||q.x!==9n||q.c!==7n||q.passive!==8n*n||r.kind!=="silent"||r.x!==11n||r.t!==n||r.passive!==8n*n)throw Error("huge seek mismatch");
 return {randomWords:1000,checks,logicalSilentPrefix:"2^4096",dagNodes:T.nodes.length,seekVisits:q.visits,silentVisits:r.visits,firstCarry:{index:"2^4096 (zero-based)",state:String(q.x),carry:String(q.c),passive:"8 * 2^4096"}};
}
module.exports=timedLib;
if(require.main===module) console.log(JSON.stringify(timedTests(lib),null,2));
