"use strict";
const {bitModel}=require("./exact_unary_transducer.cjs");
function backwardSearch(m,opts={}){
 const Z=4,O=5,E=m.E,min=opts.min??4,rounds=opts.rounds??40,cap=opts.cap??200000;
 function guard(){
  // states: 0 before head, 1 after head, 2 in gap, 3..(2+min) in ones (count saturated), last accept
  let d=Array.from({length:4+min},()=>({accept:false,t:new Map})),a=3+min;
  d[0].t=new Map([[0,1],[1,1]]);d[1].t=new Map([[Z,2],[E,a]]);d[2].t=new Map([[Z,2],[O,3]]);
  for(let i=1;i<=min;i++){let j=2+i;d[j].t.set(O,2+Math.min(i+1,min));if(i===min){d[j].t.set(Z,2);d[j].t.set(E,a)}}
  d[a].accept=true;return d
 }
 function canonical(d){
  let rev=d.map(()=>[]),live=new Set,stack=[];
  for(let i=0;i<d.length;i++){if(d[i].accept){live.add(i);stack.push(i)}for(let j of d[i].t.values())rev[j].push(i)}
  for(let i=0;i<stack.length;i++)for(let j of rev[stack[i]])if(!live.has(j)){live.add(j);stack.push(j)}
  if(!live.has(0))return [{accept:false,t:new Map}];
  let p=d.map(x=>+x.accept);
  for(;;){let mp=new Map,q=d.map((x,i)=>{let s=+x.accept+"|"+[...x.t].filter(([,j])=>live.has(j)).sort((a,b)=>a[0]-b[0]).map(([a,b])=>a+":"+p[b]).join(",");if(!mp.has(s))mp.set(s,mp.size);return mp.get(s)});if(q.every((v,i)=>v===p[i]))break;p=q}
  let reps=new Map;for(let i=0;i<d.length;i++)if(live.has(i)&&!reps.has(p[i]))reps.set(p[i],i);
  let order=[p[0]],ids=new Map([[p[0],0]]),out=[];
  for(let i=0;i<order.length;i++){let x=d[reps.get(order[i])],t=new Map;for(let [a,j] of [...x.t].sort((a,b)=>a[0]-b[0]))if(live.has(j)){let z=p[j];if(!ids.has(z)){ids.set(z,order.length);order.push(z)}t.set(a,ids.get(z))}out.push({accept:x.accept,t})}
  return out
 }
 const serial=d=>d.map(x=>[+x.accept,[...x.t].sort((a,b)=>a[0]-b[0])]);
 const accepts=(d,w)=>{let i=0;for(let t of w){i=d[i].t.get(t);if(i===undefined)return false}return d[i].accept}
 function preAll(d){
  let q=[],ix=new Map(),res=[];
  const bk=b=>m.key(b.s)+"/"+b.o;
  function get(i,bs){let a=[...new Map(bs.map(b=>[bk(b),b])).entries()].sort((a,b)=>a[0].localeCompare(b[0])),key=i+"|"+a.map(x=>x[0]).join(";");let j=ix.get(key);if(j===undefined){j=q.length;ix.set(key,j);q.push({i,bs:a.map(x=>x[1])})}return j}
  const adv=(o,ts)=>{for(let t of ts){if(o<0)return -1;o=d[o].t.get(t)??-1}return o};
  get(0,[]);
  for(let k=0;k<q.length;k++){
   if(q.length>cap)return {cap:q.length};
   let {i,bs}=q[k],t=new Map;
   let accept=d[i].accept&&bs.length>0&&bs.every(b=>b.s.z===2&&b.o>=0&&d[b.o].accept);
   for(let [a,j] of d[i].t){
    if(k===0){if(a>1)throw Error("bad guard head");t.set(a,get(j,m.init(a).map(s=>({s,o:0}))));continue}
    let out=[],bad=false;
    for(let b of bs){let r=m.step(b.s,a);if(r.bad){bad=true;break}for(let z of r.out){let o=adv(b.o,z.e);if(o<0&&(z.s.z===1||z.s.z===2||z.s.stage==="headTail")){bad=true;break}out.push({s:z.s,o})}if(bad)break}
    if(!bad&&out.length)t.set(a,get(j,out))
   }
   res.push({accept,t})
  }
  return {d:canonical(res),raw:q.length}
 }
 let d=opts.dfa?opts.dfa.map(([a,t])=>({accept:!!a,t:new Map(t)})):guard();d=canonical(d);
 let root=m.word([20,1,14]),hist=[];
 for(let i=0;i<rounds;i++){
  let b=preAll(d);if(b.cap)return {min,hist,last:b,dfa:serial(d)};
  let same=JSON.stringify(serial(b.d))===JSON.stringify(serial(d));d=b.d;
  let ok=accepts(d,root);hist.push({i,states:d.length,raw:b.raw,root:ok});
  if(!ok||same)return {min,hist,closed:same,root:ok,dfa:serial(d)}
 }
 return {min,hist,root:accepts(d,root),dfa:serial(d)}
}
module.exports={backwardSearch};
if(require.main===module){let [min=4,rounds=40,cap=100000]=process.argv.slice(2).map(Number);let v=backwardSearch(bitModel(),{min,rounds,cap});console.log(JSON.stringify({...v,dfa:v.closed?v.dfa:undefined},null,2))}
