#!/usr/bin/env node
"use strict";
// Discovery only: all output candidates must pass the original FastBiDFA Lean checker.
// Usage: node compress_congruence.cjs input.json > candidate.json
const fs=require("node:fs");
function optimize(j,rounds=12,width=300){
const tr=j.table.replaceAll("_","").match(/.../g).map(v=>v==="---"?null:[+v[0],+(v[1]==="R"),v.charCodeAt(2)-65]);
function close(d,cap=30000){
 const L=d[0].length/2,R=d[1].length/2,edges=[Array.from({length:L},()=>[]),Array.from({length:R},()=>[])],wait=[Array.from({length:L},()=>[]),Array.from({length:R},()=>[])],seen=new Uint8Array(12*L*R),S=[],obs=[new Int32Array(2*L).fill(-1),new Int32Array(2*R).fill(-1)];
 let fail=false,ec=0;
 function add(s,l,r){const id=(s*L+l)*R+r;if(seen[id])return;seen[id]=1;S.push([s,l,r]);if(!tr[s]||S.length>cap)fail=true}
 function pop(t,b,src){const [s,l,r]=t,[w,side,q]=tr[s];if(side)add(2*q+b,d[0][2*l+w],src);else add(2*q+b,src,d[1][2*r+w])}
 function edge(side,old,b,dest){const key=2*old+b;if(obs[side][key]>=0)return;obs[side][key]=dest;edges[side][dest].push([b,old]);ec++;for(const t of wait[side][dest]){pop(t,b,old);if(fail)return}}
 edge(0,0,0,0);edge(1,0,0,0);add(0,0,0);
 for(let i=0;i<S.length&&!fail;i++){const t=S[i],[s,l,r]=t,[w,side]=tr[s],other=1-side,old=side?l:r,x=side?r:l;edge(other,old,w,d[other][2*old+w]);if(fail)break;wait[side][x].push(t);for(const [b,src] of edges[side][x]){pop(t,b,src);if(fail)break}}
 return fail?null:{S,obs,ec};
}
function merge(d,w,side,a,b){const old=w.obs[side],n=old.length/2,p=Array.from({length:n},(_,i)=>i),out=Array.from({length:n},(_,i)=>[old[2*i],old[2*i+1]]),find=x=>{while(p[x]!==x){p[x]=p[p[x]];x=p[x]}return x},todo=[[a,b]];for(let i=0;i<todo.length;i++){let [u,v]=todo[i].map(find);if(u===v)continue;if(u>v)[u,v]=[v,u];p[v]=u;for(let bit=0;bit<2;bit++){let x=out[u][bit],y=out[v][bit];if(x<0)out[u][bit]=y;else if(y>=0)todo.push([x,y])}}const ids=new Map(),m=Array.from({length:n},(_,i)=>{const v=find(i);if(!ids.has(v))ids.set(v,ids.size);return ids.get(v)}),z=Array(ids.size*2).fill(0);for(const [u,k] of ids)for(let bit=0;bit<2;bit++)if(out[u][bit]>=0)z[2*k+bit]=m[out[u][bit]];const ds=d.slice();ds[side]=z;return ds}
let d=j.dfa,w=close(d);if(!w||w.S.length!==j.states||w.ec!==j.edges)throw Error("input closure mismatch");const history=[],score=(w,d)=>w.S.length+w.ec+d.reduce((n,x)=>n+x.length/2,0);
for(let round=0;round<rounds;round++){
 const candidates=[];
 for(let side=0;side<2;side++){const n=d[side].length/2,mask=Array(n).fill(0),labels=Array.from({length:n},()=>new Set());for(const [s,l,r] of w.S){let a=side?r:l,b=side?l:r;mask[a]|=1<<s;labels[a].add(s*1024+b)}for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){if(mask[a]!==mask[b])continue;const A=labels[a],B=labels[b];let inBoth=0;for(const k of A)if(B.has(k))inBoth++;let sim=inBoth/(A.size+B.size-inBoth);let compat=0;for(let bit=0;bit<2;bit++){let x=w.obs[side][2*a+bit],y=w.obs[side][2*b+bit];if(x===y||x<0||y<0)compat++}candidates.push([sim+compat*.2,side,a,b])}}
 candidates.sort((a,b)=>b[0]-a[0]);let best=null;for(const [_,side,a,b] of candidates.slice(0,width)){const ds=merge(d,w,side,a,b),ww=close(ds,Math.max(10000,w.S.length*2));if(ww&&score(ww,ds)<score(w,d)&&(!best||score(ww,ds)<score(best.w,best.ds)))best={ds,w:ww,side,a,b};}
 if(!best)break;
 d=best.ds;w=best.w;history.push({pair:[best.side,best.a,best.b],states:w.S.length,edges:w.ec,sizes:d.map(x=>x.length/2)});
}
return {table:j.table,dfa:d,states:w.S.length,edges:w.ec,history,original:[...j.dfa.map(x=>x.length/2),j.states,j.edges],method:"deterministic partial-transition congruence closure with exact reachable two-stack re-saturation"}
}
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
console.log(JSON.stringify(optimize(input,Number(process.argv[3]||16),Number(process.argv[4]||240))));

