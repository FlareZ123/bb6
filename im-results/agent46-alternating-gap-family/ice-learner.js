"use strict";
const {K,apply,checkD,runD}=require("./strict-transducer.js");
function minimize(D){
 let n=D.tr.length,part=D.acc.map(x=>+!!x);
 while(true){let m=new Map(),p=[];for(let i=0;i<n;i++){let k=(D.acc[i]?1:0)+":"+D.tr[i].map(j=>part[j]).join(",");if(!m.has(k))m.set(k,m.size);p.push(m.get(k))}
  if(p.every((x,i)=>x===part[i]))break;part=p;
 }
 let reps=[];for(let i=0;i<n;i++)if(reps[part[i]]===undefined)reps[part[i]]=i;
 let tr=[],acc=[],seen=new Map(),q=[];const id=s=>{if(!seen.has(s)){seen.set(s,q.length);q.push(s)}return seen.get(s)};id(part[0]);for(let i=0;i<q.length;i++){let r=reps[q[i]];tr.push(D.tr[r].map(j=>id(part[j])));acc.push(!!D.acc[r])}
 return {tr,acc}
}
function learn(data,opts={}){
 const trans=[],labels=[],depth=[];const fresh=d=>{trans.push(...Array(K).fill(-1));labels.push(0);depth.push(d);return labels.length-1};fresh(0);
 function add(w){let i=0;for(let g of w){let a=i*K+Number(g);if(trans[a]<0)trans[a]=fresh(depth[i]+1);i=trans[a]}return i}
 let ps=data.pos.map(add),ns=data.neg.map(add),edges=data.imp.map(([x,y])=>[add(x),add(y)]),N=labels.length;
 let par=Int32Array.from({length:N},(_,i)=>i),tr=Int32Array.from(trans),tests=0,accepted=0;
 function find(p,i){let j=i;while(p[j]!==j)j=p[j];while(p[i]!==i){let k=p[i];p[i]=j;i=k}return j}
 function mark(p){
  let a=new Int8Array(N);
  for(let i of ps)a[find(p,i)]=1;
  for(let i of ns){let j=find(p,i);if(a[j]===1)return null;a[j]=-1}
  let changed=true;
  while(changed){changed=false;for(let [x0,y0] of edges){let x=find(p,x0),y=find(p,y0);
   if(a[x]===1){if(a[y]===-1)return null;if(a[y]===0){a[y]=1;changed=true}}
   if(a[y]===-1){if(a[x]===1)return null;if(a[x]===0){a[x]=-1;changed=true}}
  }}
  return a;
 }
 function merge(a,b){
  tests++;let p=par.slice(),t=tr.slice(),queue=[[a,b]],merges=0;
  for(let j=0;j<queue.length;j++){let [x,y]=queue[j];x=find(p,x);y=find(p,y);if(x===y)continue;p[y]=x;merges++;
   for(let g=0;g<K;g++){let u=t[x*K+g],v=t[y*K+g];if(u<0){if(v>=0)t[x*K+g]=v}else if(v>=0)queue.push([u,v])}
  }
  let a2=mark(p);if(!a2)return null;return {p,t,a:a2,merges};
 }
 let red=[0],a=mark(par);if(!a)throw Error("inconsistent sample");let iter=0;
 while(true){
  let rs=[...new Set(red.map(i=>find(par,i)))],R=new Set(rs),blue=new Set;
  for(let r of rs)for(let g=0;g<K;g++){let b=tr[r*K+g];if(b>=0){b=find(par,b);if(!R.has(b))blue.add(b)}}
  if(!blue.size)break;
  let bs=[...blue].sort((x,y)=>depth[x]-depth[y]||x-y),b=bs[0],best=null;
  for(let r of rs){let q=merge(r,b);if(q&&(!best||q.merges>best.merges)){best=q;if(!opts.score)break}}
  if(best){par=best.p;tr=best.t;a=best.a;accepted++;red=rs}else red=[...rs,b];iter++;
 }
 // Make all unlabeled classes rejecting; implication propagation has ensured closure.
 let ids=new Map,q=[],rows=[],acc=[];const id=i=>{i=i<0?-1:find(par,i);if(!ids.has(i)){ids.set(i,q.length);q.push(i)}return ids.get(i)};id(0);
 for(let j=0;j<q.length;j++){let i=q[j];rows.push(Array.from({length:K},(_,g)=>id(i<0?-1:tr[i*K+g])));acc.push(i>=0&&a[i]===1)}
 return {D:minimize({tr:rows,acc}),stats:{N,tests,accepted,iter}};
}
function initial(opts={}){
 let pos=[],neg=[],imp=[],w="202";const n=opts.positive||60;
 for(let i=0;i<n;i++){pos.push(w);let q=apply(w);if(q.bad)throw Error("root bad");w=q.out}
 const len=opts.negativeLength??3,depth=opts.negativeDepth??3;
 function enumerate(w,k){let u=w;for(let j=0;j<depth;j++){let q=apply(u);if(q.bad){neg.push(w);break}u=q.out}if(k)for(let g=0;g<K;g++)enumerate(w+g,k-1)}
 enumerate("",len);
 return {pos,neg,imp}
}
function run(data,opts={}){
 const start=Date.now(),out=[],seenN=new Set(data.neg),seenI=new Set(data.imp.map(x=>x.join(":")));
 let D,last;
 for(let i=0;i<(opts.rounds||100);i++){
  let r=learn(data,opts);D=r.D;last=checkD(D,opts.batch||20);
  out.push({i,states:D.tr.length,pt:r.stats.N,tests:r.stats.tests,neg:data.neg.length,imp:data.imp.length,ce:last.ces.slice(0,2)});
  if(last.ok)return {ok:true,D,data,out};
  let changed=false;
  for(let c of last.ces){if(c.bad){if(!seenN.has(c.x)){data.neg.push(c.x);seenN.add(c.x);changed=true}}
   else{let k=c.x+":"+c.y;if(!seenI.has(k)){data.imp.push([c.x,c.y]);seenI.add(k);changed=true}}
  }
  if(!changed)throw Error("learner violated known constraints");
  if(Date.now()-start>(opts.ms||10000))break;
 }
 return {ok:false,D,data,out};
}
module.exports={learn,initial,run,minimize};
