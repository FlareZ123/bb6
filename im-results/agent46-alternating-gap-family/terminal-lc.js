"use strict";
// Exact finite language certificate for terminal LC phases. All words use gaps 0..5.
// No cutoff on the number of 200 blocks or on the lengths of 3 runs.
const {scan,action}=require("./odd-rank-extended.js");
const K=6;
function nfa(){
 const tr=[],eps=[],acc=[];
 return {tr,eps,acc,state(a=false){tr.push(Array.from({length:K},()=>[]));eps.push([]);acc.push(a);return tr.length-1},
 edge(s,w,t){if(!w.length){eps[s].push(t);return;}for(let i=0;i<w.length;i++){const q=i===w.length-1?t:this.state(),g=Number(w[i]);if(!Number.isInteger(g)||g<0||g>=K)throw Error("alphabet");tr[s][g].push(q);s=q;}}};
}
function minimize(d){
 let cls=d.acc.map(Number);
 for(;;){const m=new Map(),c=d.tr.map((r,i)=>{const k=[+d.acc[i],...r.map(j=>cls[j])].join(",");if(!m.has(k))m.set(k,m.size);return m.get(k)});if(c.every((x,i)=>x===cls[i]))break;cls=c}
 const tr=[],acc=[];for(let i=0;i<cls.length;i++){tr[cls[i]]=d.tr[i].map(j=>cls[j]);acc[cls[i]]=d.acc[i]}if(cls[0]!==0)throw Error("start");return {tr,acc};
}
function det(n,start=0){
 const close=xs=>{const s=new Set(xs),q=[...s];for(let i=0;i<q.length;i++)for(const v of n.eps[q[i]])if(!s.has(v)){s.add(v);q.push(v)}return q.sort((a,b)=>a-b)};
 const tr=[],acc=[],keys=new Map(),sets=[];
 const id=xs=>{const a=close(xs),k=a.join(",");if(!keys.has(k)){keys.set(k,sets.length);sets.push(a)}return keys.get(k)};
 id([start]);for(let i=0;i<sets.length;i++){const s=sets[i];acc.push(s.some(x=>n.acc[x]));tr.push(Array.from({length:K},(_,g)=>id(s.flatMap(x=>n.tr[x][g]))));if(sets.length>50000)throw Error("DFA limit")}
 return minimize({tr,acc});
}
function live(d){
 const a=d.acc.slice(),rev=d.tr.map(()=>[]),q=[];
 for(let i=0;i<a.length;i++){if(a[i])q.push(i);for(const j of d.tr[i])rev[j].push(i)}
 for(let i=0;i<q.length;i++)for(const j of rev[q[i]])if(!a[j]){a[j]=true;q.push(j)}
 return a;
}
// prefix 3^v (200 3*)^h 2, with v=0, v>0 or unrestricted;
// h=0, h>=1 or unrestricted. Thus each regular language is exact.
function language(prefix,vPositive,tail="plus"){
 const n=nfa(),s=n.state(),a=n.state(true),u=n.state(),v=n.state();let b=n.state();
 n.edge(s,prefix,b);
 if(vPositive===true){let c=n.state();n.edge(b,"3",c);n.edge(c,"3",c);b=c}
 else if(vPositive===null)n.edge(b,"3",b);
 if(tail==="zero"){n.edge(b,"2",a);return det(n)}
 if(tail==="plus"){const y=n.state();n.edge(b,"200",y);n.edge(y,"3",y);b=y}
 else if(tail!=="any")throw Error("tail kind");
 n.edge(b,"",u);n.edge(u,"2",a);n.edge(u,"200",v);n.edge(v,"3",v);n.edge(v,"",u);
 return det(n);
}
function round(d,f){
 const co=live(d),n=nfa(),start=n.state(),end=n.state(true);
 if(!co[0])return {d:det(n),halt:false,even:false};
 // Halt recognition is independent of decoder parity: scan null is the F1 query.
 let h=false;const sq=[[0,["A",1]]],ss=new Set(["0:A,1"]);
 for(let i=0;i<sq.length;i++){const [a,t]=sq[i];if(d.acc[a]&&scan(f,t,null)===null)h=true;
  for(let g=0;g<K;g++){const b=d.tr[a][g];if(!co[b])continue;const z=scan(f,t,g);if(z===null){h=true;continue;}const k=b+":"+z[0].join(",");if(!ss.has(k)){ss.add(k);sq.push([b,z[0]])}}
 }
 let even=false;const q=[],m=new Map();
 function id(a,t,started,odd){const k=JSON.stringify([a,t,started,odd]);if(!m.has(k)){m.set(k,q.length);q.push({a,t,started,odd,node:n.state()})}return q[m.get(k)].node}
 n.edge(start,"",id(0,[["A",1],1],false,true));id(0,[["A",1],0],true,false);
 function strip(w,b){let j=0;if(!b)while(w[j]===3)j++;return w.slice(j)}
 function checked(w){if(w.some(x=>!Number.isInteger(x)||x<0||x>=K))throw Error("output alphabet not closed");return w}
 for(let i=0;i<q.length;i++){const {a,t,started,odd,node}=q[i];
  if(d.acc[a])for(const [u,w] of action(f,t,null))if(u[0][0]==="copy"){if(odd)n.edge(node,strip(checked(w),started),end);else{checked(w);even=true;}}
  for(let g=0;g<K;g++){const b=d.tr[a][g];if(!co[b])continue;
   for(const [u,w] of action(f,t,g)){const z=strip(checked(w),started);n.edge(node,z,id(b,u,started||z.length>0,odd))}
  }
 }
 return {d:det(n),halt:h,even};
}
function classify(f,prefix,vPositive=false,tail="plus"){
 let d=language(prefix,vPositive,tail),log=[];
 for(let i=0;i<80&&live(d)[0];i++){const z=round(d,f);log.push({states:d.tr.length,halt:z.halt,even:z.even});d=z.d;}
 if(live(d)[0])throw Error("odd language not exhausted "+JSON.stringify([f,prefix,vPositive,tail]));
 return {f,prefix,vPositive,tail,halt:log.some(x=>x.halt),even:log.some(x=>x.even),rounds:log.length,log};
}
function certify(){const out=[],add=(label,f,p,v=false,t="plus")=>out.push({label,...classify(f,p,v,t)});
 for(const f of ["1LC","0LC"]){
  // Non-gate short-budget collision exceptions. T2 has >=1 terminal wrapper.
  add("shortage-one",f,"20");
  for(const [b,p] of [[2,"20203"],[3,"203203"],[4,"20202"],[6,"20201"],[7,"203201"],[8,"20200"]])add("r0-s0-b"+b,f,p);
  // Direct gate at the last child stage, all small counters (covers b0,b5).
  for(let y=0;y<=5;y++)add("direct-r0-y"+y,f,"1"+"3".repeat(y));
  // Enclosed gate last child stage (b1).
  for(let y=2;y<=4;y++)add("enclosed-r0-y"+y,f,"2001"+"3".repeat(y));
  // r=1,2 direct gate: b5 (all s<=3), b0 (shifted s).
  for(const r of [1,2])for(let s=0;s<4;s++)for(const v of [false,true])for(const t of ["zero","plus"]){
   add("direct-r"+r+"-s"+s,f,"1"+"3".repeat(2*r+s)+(r===1?"201":"202"),v,t);
  }
  // Residual 1LC shortfalls after a second signed collision.
  // Includes r>=3 b5, and b0 r>=2 s=0 (second row below).
  if(f==="1LC")for(const [i,p] of ["203202","20201","203201","20200"].entries())for(const v of [false,true])for(const t of ["zero","plus"]){
   add("second-collision-s"+i,f,p,v,t);
  }
 }
 return out;
}
module.exports={nfa,det,minimize,live,language,round,classify,certify};
if(require.main===module)console.log(JSON.stringify(certify(),null,2));
