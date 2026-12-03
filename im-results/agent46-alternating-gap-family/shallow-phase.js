"use strict";
// First-phase partition for E(m,x)=20 3^m 4 3^x 2, all nine literal variants.
const {nfa,det,minimize,live,language,round:lcRound}=require("./terminal-lc.js");
const std=require("./odd-rank.js"),ext=require("./odd-rank-extended.js");
const K=6;
function standardRound(d,f){
 const co=live(d),n=nfa(),start=n.state(),end=n.state(true);
 if(!co[0])return {d:det(n),halt:false,even:false};
 // Independent deterministic scan control, without guessed decoder parity.
 let halt=false,even=false;const sq=[[0,0]],ss=new Set(["0:0"]);
 for(let i=0;i<sq.length;i++){
  const [a,t]=sq[i];
  for(let g=0;g<K;g++){
   const b=d.tr[a][g];if(!co[b])continue;
   if(t===3&&g===0){halt=true;continue;}
   const u=t===0?(g===3?0:g===2?1:g===1?3:12):t===1?(g===1?1:g===0?2:g===2?0:12):t===2?(g===0?0:12):t===3?(f==="1LA"&&g===1?0:12):12;
   const k=b+":"+u;if(!ss.has(k)){ss.add(k);sq.push([b,u])}
  }
 }
 const q=[],m=new Map();
 function id(a,t,started,odd){const k=[a,t,+started,+odd].join(",");if(!m.has(k)){m.set(k,q.length);q.push({a,t,started,odd,node:n.state()})}return q[m.get(k)].node}
 n.edge(start,"",id(0,1,false,true));id(0,0,true,false);
 function strip(w,b){let j=0;if(!b)while(w[j]===3)j++;return w.slice(j)}
 function checked(w){if(w.some(x=>!Number.isInteger(x)||x<0||x>=K))throw Error("output alphabet not closed");return w}
 for(let i=0;i<q.length;i++){
  const {a,t,started,odd,node}=q[i],z=std.end(f,t);
  if(d.acc[a]&&z!==null){if(odd)n.edge(node,strip(checked(z),started),end);else{checked(z);even=true;}}
  for(let g=0;g<K;g++){
   const b=d.tr[a][g];if(!co[b])continue;
   const z=std.action(f,t,g);if(z===null)continue;const [u,w]=z,v=strip(checked(w),started);
   n.edge(node,v,id(b,u,started||v.length>0,odd));
  }
 }
 return {d:det(n),halt,even};
}
function accept(d,s){let a=0;for(let g of s)a=d.tr[a][+g];return d.acc[a]}
function removeRay(d){
 const tr=[],acc=[],states=[],map=new Map();
 function id(a,b){let k=a+":"+b;if(!map.has(k)){map.set(k,states.length);states.push([a,b])}return map.get(k)}
 id(0,0);for(let i=0;i<states.length;i++){let [a,b]=states[i];acc.push(d.acc[a]&&b!==2);tr.push(d.tr[a].map((c,g)=>id(c,b===0&&g===2?1:b===1&&g===0?2:3)))}
 return minimize({tr,acc});
}
function probe(f,m,x,star=false){
 let d=language("20"+"3".repeat(m)+"4"+"3".repeat(x),star?null:false,"zero"),log=[],h=false,e=false,ray=false;
 const round=ext.variants.includes(f)?lcRound:standardRound;
 for(let i=0;i<100&&live(d)[0];i++){
  if(accept(d,"20")){ray=true;d=removeRay(d);}
  if(!live(d)[0])break;
  let z=round(d,f);h||=z.halt;e||=z.even;log.push([d.tr.length,z.halt,z.even]);d=z.d;
 }
 if(live(d)[0])throw Error("unclosed "+JSON.stringify([f,m,x,star]));
 return {f,m,x,star,halt:h,even:e,ray,rounds:log.length,log};
}
function certify(){
 let out=[];for(const f of [...std.variants,...ext.variants])for(let m=0;m<9;m++)for(let x=0;x<=2;x++){
  const z=probe(f,m,x,x===2),expected=f==="0RB"&&m===8&&x===0||f==="1LA"&&(m===5&&x===1||m===7&&x===0);
  if(z.halt||z.ray!==expected||z.even===expected)throw Error("classification mismatch "+JSON.stringify(z));out.push(z);
 }
 return out;
}
module.exports={standardRound,removeRay,probe,certify};
if(require.main===module)console.log(JSON.stringify(certify(),null,2));
