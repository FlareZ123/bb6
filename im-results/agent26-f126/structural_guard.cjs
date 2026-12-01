"use strict";
const {bitModel}=require("./exact_unary_transducer.cjs");
function mkGuard(opts={}){
 const q=[],ix=new Map(),d=[],bump=(n,cap,mod)=>n<cap?n+1:cap+(n-cap+1)%mod;
 const get=s=>{let k=s.join(","),i=ix.get(k);if(i===undefined){i=q.length;ix.set(k,i);q.push(s)}return i};
 const first=(h,g,x)=>h===1?(g===1?x%6===5&&x>=5:g>=4&&x%6===0&&x>=6):x>=6||(g===1&&x===4);
 const deep=x=>x>=6&&(x%6===0||(x>=11&&x%6===5));
 const prevGood=(h,dep,ig,px,g)=>{if(dep===0)return true;if(px%2&&!(dep===1&&h===1&&ig===1)){if(opts.oddOut!==false&&!(g>=5&&g%2))return false;}if(dep===1&&h===1&&g%2)return false;if(dep===1&&px===4&&g%2)return false;if(g%2&&g<=3&&px!==6)return false;if(g===1&&ig%2)return false;return true};
 const nextGood=(h,dep,ig,px,g,x)=>{if(dep===0)return first(h,g,x);if(!deep(x))return false;if(g%2&&g<=3&&x%6!==0)return false;return true};
 get(["start"]);
 for(let i=0;i<q.length;i++){let s=q[i],t=new Map;let [phase,h,dep,ig,px,g,x]=s;const a=(tok,st)=>t.set(tok,get(st));
 if(phase==="start"){a(0,["gap",0,0,0,0,0]);a(1,["gap",1,0,0,0,0]);}
 if(phase==="gap"){a(4,["gap",h,dep,ig,px,bump(g,5,2)]);if(g>0&&prevGood(h,dep,ig,px,g))a(5,["ones",h,dep,ig,px,g,1]);if(g===0&&dep===0)a(3,["end"])}
 if(phase==="ones"){a(5,["ones",h,dep,ig,px,g,bump(x,12,6)]);if(nextGood(h,dep,ig,px,g,x)){
 let nd=Math.min(2,dep+1);a(4,["gap",h,nd,g,x,1]);a(3,["end"])}}
 d.push({accept:phase==="end",t});
 } 
 return trim(d)
}
function trim(d){
 let rev=d.map(()=>[]),live=new Set,stack=[];for(let i=0;i<d.length;i++){if(d[i].accept){live.add(i);stack.push(i)}for(let j of d[i].t.values())rev[j].push(i)}
 for(let i=0;i<stack.length;i++)for(let j of rev[stack[i]])if(!live.has(j)){live.add(j);stack.push(j)}
 let order=[0],ids=new Map([[0,0]]),out=[];for(let i=0;i<order.length;i++){let x=d[order[i]],t=new Map;for(let [a,j] of x.t)if(live.has(j)){if(!ids.has(j)){ids.set(j,order.length);order.push(j)}t.set(a,ids.get(j))}out.push({accept:x.accept,t})}
 return out
}
function minimize(d){
 let c=d.map(x=>+x.accept);for(let n=0;;n++){let ix=new Map(),cn=d.map(x=>0);for(let i=0;i<d.length;i++){let k=[+d[i].accept,...[0,1,3,4,5].map(t=>d[i].t.has(t)?c[d[i].t.get(t)]:-1)].join(",");if(!ix.has(k))ix.set(k,ix.size);cn[i]=ix.get(k)}if(cn.every((x,i)=>x===c[i]))break;c=cn}
 let o=[];for(let i=0;i<d.length;i++)if(!o[c[i]])o[c[i]]={accept:d[i].accept,t:new Map([...d[i].t].map(([t,j])=>[t,c[j]]))};return o
}
function teacher(m,d,cap=1000000){
 let suffix=new Map,rev=d.map(()=>[]),q0=[];for(let i=0;i<d.length;i++){if(d[i].accept){suffix.set(i,[]);q0.push(i)}for(let [t,j] of d[i].t)rev[j].push([i,t])}
 for(let k=0;k<q0.length;k++)for(let [i,t] of rev[q0[k]])if(!suffix.has(i)){suffix.set(i,[t,...suffix.get(q0[k])]);q0.push(i)}
 let q=[],ix=new Set;function get(i,s,o,parent,t,e){let k=i+"/"+m.key(s)+"/"+o;if(ix.has(k))return;ix.add(k);q.push({i,s,o,parent,t,e})}
 const adv=(o,ts)=>{for(let t of ts){if(o<0)return -1;o=d[o].t.get(t)??-1}return o};
 function input(k,t,suf=[]){let a=[t];while(k>=0){a.push(q[k].t);k=q[k].parent}return a.reverse().concat(suf)}
 function output(k,e){let a=[e];while(k>=0){a.push(q[k].e);k=q[k].parent}return a.reverse().flat()}
 for(let [h,i] of d[0].t)for(let s of m.init(h))get(i,s,0,-1,h,[]);
 for(let k=0;k<q.length;k++){if(q.length>cap)return {cap:q.length};let a=q[k];
 for(let [t,j] of d[a.i].t){let r=m.step(a.s,t);if(r.bad)return {negative:input(k,t,suffix.get(j)),reason:r.bad,products:q.length};
 for(let b of r.out){let o=adv(a.o,b.e);if(b.s.z===2){if(!d[j].accept)throw Error("ended early");if(o<0||!d[o].accept)return {imp:[input(k,t),output(k,b.e)],products:q.length};}else get(j,b.s,o,k,t,b.e)}}}
 return {closed:true,products:q.length}
}
function runs(w){if(!w)return w;let o=[w[0]];for(let i=1;i<w.length-1;){let t=w[i],j=i;while(w[j]===t)j++;o.push(j-i);i=j}return o}
module.exports={mkGuard,trim,minimize,teacher,runs};
if(require.main===module){let d=minimize(mkGuard()),res=teacher(bitModel(),d);console.log(JSON.stringify({states:d.length,res,runImp:res.imp?.map(runs),runNeg:runs(res.negative)},null,2))}