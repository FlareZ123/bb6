'use strict';
const fs=require('node:fs');
function build(input,cap=64){
 const parse=(s,flip)=>s.replace(/_/g,'').match(/.{3}/g).map(x=>x==='---'?-1:+x[0]*12+((+(x[1]==='R')^flip)*6)+x.charCodeAt(2)-65);
 const trace=(t,q,mask,r,k)=>{
  const W=2*r+1;let h=r,live=[],halt=0;
  for(let i=1;i<=k;i++){
   if(h<0||h>=W)break;const e=t[2*q+((mask>>h)&1)];if(e<0){halt=i;break}
   if(e>=12)mask|=1<<h;else mask&=~(1<<h);
   h+=e%12>=6?1:-1;q=e%6;live.push({key:mask*(W+2)+h+1,q,n:i});
  }return {live,halt};
 };
 const step=(t,q,l,r)=>{const e=t[2*q+Number(r&1n)];if(e<0)return null;const w=BigInt(Math.floor(e/12));return e%12>=6?[e%6,(l<<1n)|w,r>>1n]:[e%6,l>>1n,((r>>1n)<<2n)|(w<<1n)|(l&1n)]};
 function replay(t,q,mask,r,n){
  let cells=Array.from({length:2*r+1},(_,i)=>Boolean(mask&(1<<i))),h=r;
  for(let i=1;i<=n;i++){
   if(h<0||h>=cells.length)throw Error("unknown read");
   const e=t[2*q+Number(cells[h])];if(e<0){if(i!==n)throw Error("early halt");return null}
   cells[h]=e>=12;h+=e%12>=6?1:-1;q=e%6;
  }return {q,h,cells};
 }
 function replayRoot(t,n){
  let q=0,h=0,ones=new Set();
  for(let i=0;i<n;i++){const e=t[2*q+Number(ones.has(h))];if(e<0)throw Error("root halt");if(e>=12)ones.add(h);else ones.delete(h);h+=e%12>=6?1:-1;q=e%6}
  let l=0n,r=0n;for(const x of ones){if(x<h)l|=1n<<BigInt(h-1-x);else r|=1n<<BigInt(x-h)}
  return {q,left:l.toString(16),right:r.toString(16)};
 }
 function solve(e,reverse){
  const first=reverse?e.second:e.first,second=reverse?e.first:e.second,flip1=reverse?e.flip2:e.flip1,flip2=reverse?e.flip1:e.flip2,delay1=reverse?e.delay2:e.delay1,delay2=reverse?e.delay1:e.delay2;
  const t=parse(first,flip1),u=parse(second,flip2),radius=e.radius,limit=e.limit,N=1<<(2*radius+1),tests=Array.from({length:36},()=>[]);
  for(let mask=0;mask<N;mask++){
   const aa=Array.from({length:6},(_,q)=>trace(t,q,mask,radius,limit)),bb=Array.from({length:6},(_,q)=>trace(u,q,mask,radius,limit));
   for(let p=0;p<36;p++){
    const a=aa[Math.floor(p/6)],b=bb[p%6],opt=new Map();
    if(a.halt&&b.halt)opt.set(36,[a.halt,b.halt]);
    for(const x of a.live)for(const y of b.live)if(x.key===y.key){const s=6*x.q+y.q,old=opt.get(s);if(!old||x.n-y.n<old[0]-old[1])opt.set(s,[x.n,y.n]);}
    tests[p].push([...opt].map(([s,[a,b]])=>({s,a,b,c:a-b})));
   }
  }
  const P=Array(37).fill(0);
  let changed=true,passes=0;
  while(changed){
   changed=false;passes++;
   for(let p=0;p<36;p++){
    if(P[p]===Infinity)continue;
    let v=P[p];
    for(const row of tests[p]){
     let z=Infinity;for(const o of row)z=Math.min(z,o.c+P[o.s]);
     v=Math.max(v,z);
    }
    if(v>cap)v=Infinity;
    if(v>P[p]){P[p]=v;changed=true}
   }
  }
  const seen=new Map();let q=0,l=0n,r=0n;
  for(let i=0;i<=1000;i++){
   const key=l.toString(16)+','+r.toString(16);let a=seen.get(key);if(!a){a=Array(6).fill(-1);seen.set(key,a)}if(a[q]<0)a[q]=i;
   const x=step(t,q,l,r);if(!x)break;[q,l,r]=x;
  }
  let merge=null;q=0;l=0n;r=0n;
  for(let j=0;j<=1000&&!merge;j++){
   const a=seen.get(l.toString(16)+','+r.toString(16));
   if(a)for(let p=0;p<6;p++)if(a[p]>=0&&a[p]+delay1+P[6*p+q]<=j+delay2){merge={a:a[p],b:j,q1:p,q2:q,left:l.toString(16),right:r.toString(16),potential:P[6*p+q]};break}
   const x=step(u,q,l,r);if(!x)break;[q,l,r]=x;
  }
  if(!merge)return null;
  const X=replayRoot(t,merge.a),Y=replayRoot(u,merge.b);
  if(X.q!==merge.q1||Y.q!==merge.q2||X.left!==merge.left||Y.left!==merge.left||X.right!==merge.right||Y.right!==merge.right)throw Error("root witness");
  const rules=[];
  for(let p=0;p<36;p++)if(Number.isFinite(P[p])){
   const costs=[];
   for(let mask=0;mask<N;mask++){
    const o=tests[p][mask].filter(o=>o.c+P[o.s]<=P[p]).sort((x,y)=>x.a+x.b-y.a-y.b)[0];
    if(!o)throw Error("no supported option");
    const x=replay(t,Math.floor(p/6),mask,radius,o.a),y=replay(u,p%6,mask,radius,o.b);
    if(x===null||y===null){if(x!==null||y!==null||o.s!==36)throw Error("halt mismatch")}
    else if(x.h!==y.h||x.cells.some((b,i)=>b!==y.cells[i])||6*x.q+y.q!==o.s)throw Error("live mismatch");
    if(o.a-o.b+P[o.s]>P[p])throw Error("potential inequality");
    costs.push(32*o.a+o.b);
   }
   rules.push({pair:p,potential:P[p],costs});
  }
  return {group:e.group,from:reverse?e.to:e.from,to:reverse?e.from:e.to,first,second,flip1,flip2,delay1,delay2,radius,limit,merge,passes,rules};
 }
 const key=e=>`${e.group}:${e.from}:${e.to}`;
 const old=new Set(input.dom.map(key));let novel=[],attempts=0,found=0;
 for(const e of input.equiv)for(const reverse of [false,true]){
  const id=reverse?`${e.group}:${e.to}:${e.from}`:key(e);
  if(old.has(id))continue;attempts++;const r=solve(e,reverse);if(r){novel.push(r);found++;}
 }
 const groups=new Map();
 for(const e of [...input.equiv,...input.dom,...novel]){
  if(!groups.has(e.group))groups.set(e.group,{nodes:new Set(),adj:new Map()});
  const g=groups.get(e.group);g.nodes.add(e.from);g.nodes.add(e.to);
 }
 for(const e of [...input.dom,...novel]){const g=groups.get(e.group);if(!g.adj.has(e.from))g.adj.set(e.from,[]);g.adj.get(e.from).push(e.to)}
 let oldSinks=0,newSinks=0;
 function sinks(nodes,adj){const reach=(s,t)=>{const todo=[s],seen=new Set();while(todo.length){const v=todo.pop();if(v===t)return true;if(seen.has(v))continue;seen.add(v);for(const w of adj.get(v)||[])todo.push(w)}return false};return [...nodes].filter(x=>![...nodes].some(y=>x!==y&&reach(x,y)&&(!reach(y,x)||y<x))).length}
 for(const [id,g] of groups){const a=new Map();for(const e of input.dom.filter(e=>e.group===id)){if(!a.has(e.from))a.set(e.from,[]);a.get(e.from).push(e.to)}oldSinks+=sinks(g.nodes,a);newSinks+=sinks(g.nodes,g.adj);}
 return {cap,attempts,found,oldSinks,newSinks,remainingBound:input.remainingBound-oldSinks+newSinks,novel};
}
module.exports={build};
if(require.main===module){const b='im-results/agent20-roster-merge/';const j=build(JSON.parse(fs.readFileSync(b+'macro-merges.json','utf8')),Number(process.argv[2]||64));fs.writeFileSync(process.argv[3]||'macro-potential.json',JSON.stringify(j)+'\n');console.log({...j,novel:j.novel.length})}
