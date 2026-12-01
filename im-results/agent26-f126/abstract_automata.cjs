"use strict";
const {createModel}=require("./abstract_regular.cjs");
function automataSearch(model,opts={}){
 const m=model,E=m.E,k=opts.k??3,backK=opts.backK??0,rounds=opts.rounds??80,cap=opts.cap??15000,nfaCap=opts.nfaCap??300000;
 const root=m.word([20,1,14]);
 const mkDFA=w=>{let a=[];for(let i=0;i<=w.length;i++)a.push({accept:i===w.length,t:new Map(i===w.length?[]:[[w[i],i+1]])});return a};
 const signature=(accept,items)=>`${+accept}|${items.map(([a,b])=>a+":"+b).join(",")}`;
 function partition(d,depth=Infinity){
  let p=d.map(x=>+x.accept),steps=0;
  while(steps++<depth){let mp=new Map,q=d.map(x=>{let s=signature(x.accept,[...x.t].sort((a,b)=>a[0]-b[0]).map(([a,b])=>[a,p[b]]));if(!mp.has(s))mp.set(s,mp.size);return mp.get(s)});
   let stable=q.every((v,i)=>v===p[i]);p=q;if(stable)break;
  }return p
 }
 function canonical(d){
  // remove dead states and normalize order by breadth-first traversal
  let rev=d.map(()=>[]),live=new Set,stack=[];
  for(let i=0;i<d.length;i++){if(d[i].accept){live.add(i);stack.push(i)}for(let j of d[i].t.values())rev[j].push(i)}
  for(let i=0;i<stack.length;i++)for(let j of rev[stack[i]])if(!live.has(j)){live.add(j);stack.push(j)}
  if(!live.has(0))return [{accept:false,t:new Map}];
  let p=partition(d.map(x=>({accept:x.accept,t:new Map([...x.t].filter(([,j])=>live.has(j)))})));
  let reps=new Map;for(let i=0;i<d.length;i++)if(live.has(i)&&!reps.has(p[i]))reps.set(p[i],i);
  let order=[p[0]],ids=new Map([[p[0],0]]),out=[];
  for(let i=0;i<order.length;i++){let x=d[reps.get(order[i])],t=new Map;for(let [a,j] of [...x.t].sort((a,b)=>a[0]-b[0]))if(live.has(j)){let z=p[j];if(!ids.has(z)){ids.set(z,order.length);order.push(z)}t.set(a,ids.get(z))}out.push({accept:x.accept,t})}
  return out
 }
 function serialize(d){return d.map(x=>[+x.accept,[...x.t].sort((a,b)=>a[0]-b[0])])}
 function newNFA(){let n=[];return {n,add:(accept=false)=>{let i=n.length;n.push({accept,t:new Map,eps:new Set});return i},edge:(i,a,j)=>{if(a===null)n[i].eps.add(j);else{let z=n[i].t.get(a);if(!z)n[i].t.set(a,z=new Set);z.add(j)}}}}
 function det(n,start=0){
  let clCache=new Map;
  function one(i){let z=clCache.get(i);if(z)return z;let s=new Set([i]),q=[i];for(let j=0;j<q.length;j++)for(let a of n[q[j]].eps)if(!s.has(a)){s.add(a);q.push(a)}clCache.set(i,q);return q}
  function closure(a){let s=new Set;for(let i of a)for(let j of one(i))s.add(j);return [...s].sort((a,b)=>a-b)}
  let states=[],id=new Map,d=[];
  function get(a){let s=a.join(",");let j=id.get(s);if(j===undefined){j=states.length;states.push(a);id.set(s,j)}return j}
  get(closure([start]));
  for(let q=0;q<states.length;q++){
   if(states.length>cap)return {cap:"det",states:states.length,nfa:n.length};
   let a=states[q],tr=new Map,accept=false;
   for(let i of a){let x=n[i];accept||=x.accept;for(let [t,js] of x.t){let z=tr.get(t);if(!z)tr.set(t,z=new Set);for(let j of js)z.add(j)}}
   let t=new Map;for(let [a,js] of [...tr].sort((a,b)=>a[0]-b[0]))t.set(a,get(closure(js)));d.push({accept,t})
  }
  return {d:canonical(d),raw:d.length}
 }
 function image(d){
  let {n,add,edge}=newNFA(),start=add(),accept=add(true),old=d.map(x=>add(x.accept));
  edge(start,null,old[0]);for(let i=0;i<d.length;i++)for(let [a,j] of d[i].t)edge(old[i],a,old[j]);
  let ids=new Map,q=[],par=[];
  function get(i,s,parent=-1,t=-1){
   if(s.z===1)return old[i];if(s.z===2)return d[i].accept?accept:-1;
   let key=i+"/"+m.key(s),j=ids.get(key);if(j===undefined){j=add();ids.set(key,j);q.push({i,s,j});par[j]={parent,t}}return j
  }
  function emit(i,es,j){if(j<0)return;if(!es.length){edge(i,null,j);return}for(let k=0;k<es.length;k++){let l=k===es.length-1?j:add();edge(i,es[k],l);i=l}}
  for(let [h,i] of d[0].t){if(h>1)throw Error("bad head input");for(let s of m.init(h))edge(start,null,get(i,s,-1,h))}
  for(let k=0;k<q.length;k++){
   if(n.length>nfaCap)return {cap:"nfa",states:n.length};
   let {i,s,j}=q[k];for(let [t,l] of d[i].t){let r=m.step(s,t);if(r.bad){
    let w=[t],p=j;while(p>=0){let a=par[p];w.push(a.t);p=a.parent}w.reverse();
    let seen=new Set([l]),qq=[{i:l,w:[]}];for(let a=0;a<qq.length;a++){let z=qq[a];if(d[z.i].accept){w.push(...z.w);break}for(let [x,v] of d[z.i].t)if(!seen.has(v)){seen.add(v);qq.push({i:v,w:[...z.w,x]})}}
    return {bad:r.bad,w,decoded:w.map((x,j)=>j===0?x:x===E?"$":m.decode(x)),products:q.length,nfa:n.length}
   }
   for(let v of r.out)emit(j,v.e,get(l,v.s,j,t))
   }
  }
  // Old DFA subgraph is also the identity-copy suffix; it is included in union from start only.
  return {nfa:n,products:q.length}
 }
 function widen(d){
  let f=partition(d,k),p=f;
  if(backK){
   let rev=d.map(()=>new Map);for(let i=0;i<d.length;i++)for(let [t,j] of d[i].t){let a=rev[j].get(t);if(!a)rev[j].set(t,a=[]);a.push(i)}
   let b=d.map((_,i)=>+(i===0));
   for(let i=0;i<backK;i++){let mp=new Map;b=rev.map((r,j)=>{let s=signature(j===0,[...r].sort((a,b)=>a[0]-b[0]).map(([t,is])=>[t,[...new Set(is.map(x=>b[x]))].sort((a,b)=>a-b).join(".")]));if(!mp.has(s))mp.set(s,mp.size);return mp.get(s)})}
   let mp=new Map;p=f.map((a,i)=>{let s=a+":"+b[i];if(!mp.has(s))mp.set(s,mp.size);return mp.get(s)})
  }
  let {n,add,edge}=newNFA(),ids=new Map;for(let i=0;i<d.length;i++){if(!ids.has(p[i]))ids.set(p[i],add(d[i].accept));else n[ids.get(p[i])].accept||=d[i].accept}
  for(let i=0;i<d.length;i++)for(let [a,j] of d[i].t)edge(ids.get(p[i]),a,ids.get(p[j]));
  return {...det(n,ids.get(p[0])),quotient:n.length}
 }
 let d=mkDFA(root),hist=[];
 for(let i=0;i<rounds;i++){
  let a=image(d);if(a.bad||a.cap)return {K:m.K,M:m.M,k,backK,hist,last:a,dfa:serialize(d)};
  let b=det(a.nfa);if(b.cap)return {K:m.K,M:m.M,k,backK,hist,last:b,dfa:serialize(d)};
  let same=JSON.stringify(serialize(b.d))===JSON.stringify(serialize(d));hist.push({i,states:d.length,nfa:a.nfa.length,products:a.products,union:b.d.length,raw:b.raw});
  if(same)return {K:m.K,M:m.M,k,backK,hist,closed:true,dfa:serialize(d)};
  let c=widen(b.d);if(c.cap)return {K:m.K,M:m.M,k,backK,hist,last:c,dfa:serialize(d)};
  hist.at(-1).wide=c.d.length;hist.at(-1).quotient=c.quotient;d=c.d
 }
 return {K:m.K,M:m.M,k,backK,hist,dfa:serialize(d)}
}
module.exports={automataSearch};
if(require.main===module){let [K=10,M=2,k=3,backK=1,rounds=40,cap=8000,nfaCap=150000]=process.argv.slice(2).map(Number);let v=automataSearch(createModel(K,M),{k,backK,rounds,cap,nfaCap});console.log(JSON.stringify({...v,dfa:v.closed?v.dfa:undefined},null,2))}
