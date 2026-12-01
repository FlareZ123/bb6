"use strict";
// Sound finite abstraction of F126 normalized sections; a failed check is not a halt.
function createModel(K=10,M=2){
 if(K<8||M<2||M%2||K%M)throw Error("K must be >=8 and divisible by the even modulus M");
 const C=K+M,BASE=4+C*C,S=2,E=3;
 const pair=(g,x)=>4+C*g+x,decode=t=>[Math.floor((t-4)/C),(t-4)%C];
 const cls=n=>n<K?n:K+(n%M),big=n=>n>=K;
 function shift(a,d){let l=a+d;if(l<0)throw Error("negative");if(!big(a))return [cls(l)];let o=[];for(let i=l;i<K;i+=M)o.push(i);o.push(K+l%M);return o}
 function add(a,b){if(!big(a)&&!big(b))return [cls(a+b)];let l=a+b,o=[];for(let i=l;i<K;i+=M)o.push(i);o.push(K+l%M);return o}
 // g=-1 is a head accumulator; a then denotes parity only. Otherwise a is a length class.
 const key=s=>s.z?String(s.z):[s.m,s.n,s.p,s.g,s.a].join(",");
 const init=h=>[0,1].map(p=>({m:h,n:-2,p,g:-1,a:0,z:0}));
 function plus(s,n){return s.g===-1?[{...s,a:(s.a+n)%2}]:add(s.a,n).map(a=>({...s,a}))}
 function atom(s,n,p){
  if(n<0){
   if(p===0)return [{...s,a:n===-2?1:0}];
   if(n!==-2)throw Error("bumped oldest atom cannot be B");
   return [1,3].map(g=>({...s,e:[...s.e,0],g,a:1}));
  }
  if(p===0)return plus(s,n);
  if(n===2)return plus(s,4);
  let o=[];for(let g of shift(n,-2))for(let a of (s.g===-1?[(s.a+3)%2]:shift(s.a,3))){
   o.push({...s,g,a:1,e:[...s.e,s.g===-1?a:pair(s.g,a)]});
  }return o
 }
 function finish(s,base,x=null){
  let o=[];for(let z of plus(s,base))for(let w of (x===null?[z]:plus(z,x)))o.push({...w,e:[...w.e,w.g===-1?w.a:pair(w.g,w.a)]});return o
 }
 function step(s,t){
  if(s.z===1)return {out:[{s:{z:t===E?2:1},e:[t]}]};
  if(s.z===2)return {out:[]};
  let st={g:s.g,a:s.a,e:[]},end=t===E,[g,x]=end?[0,0]:decode(t),m=s.m,out=[];
  if(!end&&(t<4||g<1||x<1))throw Error("malformed input token "+t);
  if(!end&&g<=3&&!(m===1&&g===1)){
   let need=m?(g===2?4:2):(g===1?3:g===2?4:2);
   if(x<need)return {bad:{reason:"short",m,g,x,need},out:[]};
   let odd=(x-need)%2,base=m?(g===2?5:4):(g===1?4:g===2?3:2),ns=shift(x,base-need-odd),extra=!m&&g!==1;
   for(let a of atom(st,s.n,s.p))for(let b of (extra?atom(a,2,1-s.p):[a]))for(let n of ns)
    out.push({s:{m:1-odd,n,p:extra?s.p:1-s.p,g:b.g,a:b.a,z:0},e:b.e});
   return {out}
  }
  let fone=!end&&m===1&&g===1,expected=fone||m===0?0:1;
  if(fone&&x<2)return {bad:{reason:"F1 short",m,g,x,need:2},out:[]};
  if(s.p!==expected)return {out};
  let bump=!fone&&m===0,nn=bump?(s.n<0?[-3]:shift(s.n,1)):[s.n],base=fone?3:m===0?6:5;
  for(let n of nn)for(let a of atom(st,n,s.p)){
   if(end){for(let b of finish(a,base))out.push({s:{z:2},e:[...b.e,E]})}
   else if(g===4){for(let b of finish(a,base,x))out.push({s:{z:1},e:b.e})}
   else for(let b of finish(a,base))for(let gg of (fone?[1]:shift(g,-4)))for(let xx of (fone?shift(x,-1):[x]))out.push({s:{z:1},e:[...b.e,pair(gg,xx)]})
  }return {out}
 }
 function word(w){let o=[Number(w[0]%2)];for(let j=1;j<w.length;j+=2)o.push(pair(cls(w[j]),cls(w[j+1])));o.push(E);return o}
 function outputs(w,cap=100000){
  let z=init(w[0]).map(s=>({s,e:[]})),bad=null;
  for(let i=1;i<w.length;i++){let nz=[];for(let a of z){let r=step(a.s,w[i]);if(r.bad)bad=r.bad;for(let b of r.out)nz.push({s:b.s,e:[...a.e,...b.e]});if(nz.length>cap)throw Error("word output cap")}z=nz}
  return {bad,words:[...new Set(z.filter(a=>a.s.z===2).map(a=>a.e.join(",")))]}
 }
 return {K,M,C,BASE,S,E,pair,decode,cls,key,init,step,word,outputs}
}

function concrete(w){
 let y=w[0],mode=y%2,buf=[mode?y:y-1],j=1,phase,out;
 while(true){
  let g=j>=w.length?null:w[j],x=w[j+1];
  if(g===null||g>=4){let base=mode?5:6;out=g===null?[base]:g===4?[base+x,...w.slice(j+2)]:[base,g-4,x,...w.slice(j+2)];phase=mode?1:0;if(!mode)buf[buf.length-1]++;break}
  if(mode&&g===1){if(x<2)return null;out=[3,1,x-1,...w.slice(j+2)];phase=0;break}
  let need=mode?(g===2?4:2):(g===1?3:g===2?4:2);if(x<need)return null;
  let odd=(x-need)%2,base=mode?(g===2?5:4):(g===1?4:g===2?3:2);
  if(!mode&&g!==1)buf.push(2);buf.push(base+x-need-odd);mode=1-odd;j+=2
 }
 for(let k=buf.length-1;k>=0;k--){let n=buf[k];if(!phase)out[0]+=n;else if(n===2)out[0]+=4;else{out[0]++;out=[3,n-2,...out]}phase=1-phase}
 if(out[0]===3){let q=Math.floor((out[1]-8)/4),r=(out[1]-8)%4;if(r!==1&&r!==3)throw Error("even reset gap");out=[20+6*q,r,...out.slice(2)]}
 return out
}

function testModel(K=10,N=2000,M=2){
 const m=createModel(K,M);let seed=123456789,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n},safe=0,bad=0;
 for(let i=0;i<N;i++){let w=[20+rand(100)];for(let j=rand(7);j>0;j--)w.push(1+rand(18),1+rand(24));let v=concrete(w),r=m.outputs(m.word(w));if(v===null){if(!r.bad)throw Error("missed unsafe "+w);bad++}else{if(!r.words.includes(m.word(v).join(",")))throw Error("missed output "+w+" -> "+v);safe++}}
 return {K,M,safe,bad}
}

function search(K=10,k=2,nodeCap=250000,edgeCap=5000000,rounds=30){
 const m=createModel(K),{BASE,S,E}=m,mod=BASE**(k-1),start=Array(k-1).fill(S).reduce((a,t)=>a*BASE+t,0),push=(s,t)=>(s*BASE+t)%mod;
 let grams=new Map;
 function add(s,t){let a=grams.get(s);if(!a)grams.set(s,a=new Set);let n=a.size;a.add(t);return a.size>n}
 function seed(w){let s=start;for(let t of w){add(s,t);s=push(s,t)}}
 seed(m.word([20,1,14]));
 function pass(){
  let nodes=[],ix=new Map(),rev=[],edgeCount=0,q=0;
  let live=new Set,back=new Map;
  for(let [s,ts] of grams)for(let t of ts){if(t===E){live.add(s);continue}let ns=push(s,t);if(!back.has(ns))back.set(ns,[]);back.get(ns).push(s)}
  let lq=[...live];for(let j=0;j<lq.length;j++)for(let p of back.get(lq[j])||[])if(!live.has(p)){live.add(p);lq.push(p)}
  const get=(i,o,s)=>{let key=i+"/"+o+"/"+m.key(s);let j=ix.get(key);if(j===undefined){j=nodes.length;ix.set(key,j);nodes.push({i,o,s});rev.push([])}return j};
  let ac=get(-1,-1,{z:2}),initial=[];
  for(let h of grams.get(start)||[]){if(h>1)continue;let i=push(start,h);if(live.has(i))for(let s of m.init(h))initial.push(get(i,start,s))}
  function next(a,t){let ni=push(a.i,t);if(t!==E&&!live.has(ni))return {out:[]};let r=m.step(a.s,t),out=[];
   for(let b of r.out){let o=a.o;for(let tok of b.e)o=push(o,tok);let j=b.s.z===2?ac:get(ni,o,b.s);out.push({j,e:b.e})}return {bad:r.bad,out}}
  for(q=1;q<nodes.length;q++){
   if(nodes.length>nodeCap||edgeCount>edgeCap)return {cap:true,nodes:nodes.length,edges:edgeCount};
   let a=nodes[q];for(let t of grams.get(a.i)||[]){let r=next(a,t);if(r.bad){let p=q,path=[t];while(!initial.includes(p)&&rev[p].length){let v=rev[p][0];path.push(nodes[p].i%BASE);p=v;if(path.length>100)break}path.push(nodes[p].i%BASE);return {bad:r.bad,path:path.reverse(),nodes:nodes.length,edges:edgeCount}}for(let b of r.out){rev[b.j].push(q);edgeCount++}}
  }
  let seen=new Set([ac]),stack=[ac];for(let j=0;j<stack.length;j++)for(let p of rev[stack[j]])if(!seen.has(p)){seen.add(p);stack.push(p)}
  let newGrams=new Map;function record(s,t){let a=newGrams.get(s);if(!a)newGrams.set(s,a=new Set);a.add(t)}
  for(let j of seen){if(j===ac)continue;let a=nodes[j];for(let t of grams.get(a.i)||[]){for(let b of next(a,t).out)if(seen.has(b.j)){let o=a.o;for(let tok of b.e){record(o,tok);o=push(o,tok)}}}}
  let newEdges=0;for(let [s,ts] of newGrams)for(let t of ts)if(add(s,t))newEdges++;
  return {nodes:nodes.length,edges:edgeCount,live:seen.size,newEdges}
 }
 let hist=[];for(let i=0;i<rounds;i++){let x=pass();hist.push({...x,grams:[...grams.values()].reduce((s,a)=>s+a.size,0)});if(!x.newEdges)break}
 return {K,k,hist}
}
if(typeof module!=="undefined"){module.exports={createModel,concrete,testModel,search};if(require.main===module){console.log(JSON.stringify({test:testModel(),search:search(...process.argv.slice(2).map(Number))},null,2))}}
