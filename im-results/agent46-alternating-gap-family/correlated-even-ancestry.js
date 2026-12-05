"use strict";
// Exact parametric projection of normalized first-even cells.
// Integer target parameter k; every finite output run is c + sum(x_i).
const l=require("./laminar-odd-phase.js"), sym=require("./symbolic-gap-transducer.js");
const plus=(a,b)=>{if(a.mask&b.mask)throw Error("noncopyless output");return {c:a.c+b.c,mask:a.mask|b.mask}};
function runs(f,cell,delimiters){
 const B=l.branches(f,cell.S);if(B.kind!=="even")throw Error("not even");
 const A=B.atoms;if(A[0]!==2||A[1]!==0)throw Error("no even prefix");
 let D=[2,0],R=[],e=cell.L;
 for(const a of A.slice(2)){
  if(a===3)e=plus(e,{c:1,mask:0});
  else if(typeof a==="object"&&a.kind==="run")e=plus(e,l.pull({c:a.base,vars:[a.id]},cell.M));
  else if(typeof a==="number"){R.push(e);D.push(a);e={c:0,mask:0};}
  else return null;
 }
 if(e.mask||e.c) return null;
 if(D.join(",")!==delimiters.join(","))return null;
 let used=0;for(const r of R){if(used&r.mask)throw Error("overlap");used|=r.mask;}
 return R;
}
const floor=(a,b)=>{if(b<=0n)throw Error("bad floor");return a>=0n?a/b:-((-a+b-1n)/b)};
const ceil=(a,b)=>-floor(-a,b);
const affine=(b,a=0)=>[BigInt(b),BigInt(a)];
function trim(xs,max){const q=new Map();for(const [b,a] of xs){const old=q.get(a);if(old===undefined||(max?b>old:b<old))q.set(a,b);}return [...q].map(([a,b])=>[b,a]);}
function sum(xs,ys,max){return trim(xs.flatMap(([b,a])=>ys.map(([d,c])=>[b+d,a+c])),max);}
function project(C,R,target,kmin=0,kmax=null){
 let L=BigInt(kmin),H=kmax===null?null:BigInt(kmax);
 let good=true;
 function le([b,a],[d,c]){
  const n=d-b,m=a-c;
  if(m>0n){const t=floor(n,m);H=H===null||t<H?t:H;}
  else if(m<0n){const t=ceil(-n,-m);if(t>L)L=t;}
  else if(n<0n)good=false;
  if(H!==null&&L>H)good=false;
 }
 const M=new Map();
 function get(m){if(!M.has(m))M.set(m,{lo:[affine(0)],hi:[]});return M.get(m);}
 for(const [m,a,b] of C){if(!m)throw Error("zero support guard");const z=get(m);z.lo.push(affine(a));if(b!==null)z.hi.push(affine(b));}
 for(let i=0;i<R.length;i++){
  const {c,mask}=R[i],[b,a]=target[i],v=affine(b-c,a);
  if(!mask){le(v,affine(0));le(affine(0),v);}else{const z=get(mask);z.lo.push(v);z.hi.push(v);}
 }
 if(!good)return null;
 const keys=[...M.keys()].sort((a,b)=>a-b);
 for(let i=0;i<keys.length;i++)for(let j=0;j<i;j++){const a=keys[j],b=keys[i];if((a&b)!==0&&(a&b)!==a)throw Error("nonlaminar target support");}
 const T=new Map();
 for(let i=0;i<keys.length;i++){
  const m=keys[i],z=M.get(m);let used=0,lo=[affine(0)],hi=[affine(0)];
  for(let j=i-1;j>=0;j--){
   const a=keys[j];if((a&m)!==a||(used&a))continue;
   used|=a;const child=T.get(a);lo=sum(lo,child.lo,true);hi=sum(hi,child.hi,false);
  }
  if(used!==m){hi=[];if(used!==0)throw Error("missing singleton");}
  lo=trim(lo.concat(z.lo),true);hi=trim(hi.concat(z.hi),false);
  for(const a of lo)for(const b of hi)le(a,b);
  if(!good)return null;
  T.set(m,{lo,hi});
 }
 return [L.toString(),H===null?null:H.toString()];
}
// Check a repeated shape on an entire rectangular domain, not samples.
function drift(f,S0,minimum,delta,count,expectedLead){
 let S=S0,M=minimum.map((_,i)=>({c:0,mask:1<<i})),C=new Map(M.map((e,i)=>[e.mask,[minimum[i],Infinity]])),lead={c:0,mask:0};
 for(let j=0;j<count;j++){
  const B=l.branches(f,S),valid=[];
  if(B.kind!=="odd")return false;
  for(const e of B.edges){const D=new Map(C);let ok=true;for(const g of e.guards)if(!l.constrain(D,l.pull(g.e,M),g.lo,g.hi)){ok=false;break;}if(ok&&l.feasible(D))valid.push([e,D]);}
  if(valid.length!==1)return false;
  const [e,D]=valid[0];lead=plus(lead,l.pull(e.lead,M));M=e.map.map(q=>l.pull(q,M));S=e.S;C=D;
 }
 return S.join(",")===S0.join(",")&&M.length===delta.length&&M.every((e,i)=>e.c===delta[i]&&e.mask===(1<<i))&&lead.c===expectedLead&&!lead.mask&&C.size===minimum.length&&minimum.every((n,i)=>C.get(1<<i)[0]===n&&C.get(1<<i)[1]===Infinity);
}
const cycleCache=new Map();
function verifyCycle(f,cell){
 const key=cell.S.join(","),id=f+":"+key;
 if(cycleCache.has(id))return cycleCache.get(id);
 let ok=false;
 if(key==="2,1,-1,2,0"||key==="2,0,-1,2,0"){
  ok=drift(f,cell.S,[2],[-2],5,6);
  for(const x of [0,1]){
   let G=[2,cell.S[1],...Array(x+2).fill(3),2,0],done=false;
   for(let j=0;j<20;j++){const p=sym.direct(f,G)[0];if(!p)break;G=p.G;if(!p.odd){done=!G.includes(4);break;}}
   ok=ok&&done;
  }
 }else if(key==="2,1,-1,2,1,-1,2,0"){
  ok=drift(f,cell.S,[9,2],[-9,-2],25,30);
  for(const bounds of [[[0,8],[0,null]],[[9,null],[0,1]]]){
   const r=l.solve(f,cell.S,{bounds,cap:100000});
   ok=ok&&!r.cap.length&&!r.even.some(c=>runs(f,c,[2,0,4,4,4,2]))&&r.cycle.every(c=>c.S.join(",")!==key&&verifyCycle(f,c));
  }
 }
 cycleCache.set(id,ok);return ok;
}
const targets=[
 {f:"0RB",id:"RB",kmin:28,R:[[228,9],[45,2],[8,0],[0,0]]},
 {f:"1LA",id:"LA5",kmin:36,R:[[156,9],[30,2],[5,0],[1,0]]},
 {f:"1LA",id:"LA7",kmin:32,R:[[192,9],[37,2],[7,0],[0,0]]}
];
function* cleanShapes(d){
 for(let j=0;j<3**(d+1);j++){
  let S=[2,0],v=j;
  for(let i=0;i<=d;i++){const a=v%3;v=Math.floor(v/3);if(i)S.push(4);if(a===1)S.push(3);if(a===2)S.push(-1);}
  yield S.concat(2);
 }
}
function sweep(depth=2,cap=100000,filt=null){
 const D=[2,0,4,4,4,2],report=[];
 for(const f of ["0RB","1LA"]){
  const A={f,depth,shapes:0,nodes:0,even:0,matching:0,halt:0,ray:0,cycle:0,closedCycle:0,cap:0,unknown:[],hits:[]};
  for(let d=0;d<=depth;d++)for(const S of cleanShapes(d)){
   if(filt&&!filt(S,d,f))continue;
   A.shapes++;const q=l.solve(f,S,{cap});A.nodes+=q.nodes;
   for(const kind of ["even","halt","ray","cycle","cap"])A[kind]+=q[kind].length;
   for(const c of q.cycle)if(verifyCycle(f,c))A.closedCycle++;else A.unknown.push({S,kind:"cycle",c});
   if(q.cap.length)A.unknown.push({S,kind:"cap",count:q.cap.length});
   for(const c of q.even){const R=runs(f,c,D);if(!R)continue;A.matching++;
    for(const t of targets.filter(t=>t.f===f)){const interval=project(c.C,R,t.R,t.kmin);if(interval)A.hits.push({S,id:t.id,interval,C:c.C,R,d:c.d});}
   }
  }
  report.push(A);
 }
 return report;
}
function selftest(){
 // x+y=2k+1, 0<=x<=5, 0<=y<=2, x=k (so y=k+1):
 const a=project([[1,0,5],[2,0,2],[3,0,null]],[{c:0,mask:3},{c:0,mask:1}],[[1,2],[0,1]]);
 if(JSON.stringify(a)!=='["0","1"]')throw Error("interval test");
 // Compare exact projection against enumeration on bounded laminar problems.
 let seed=341,checks=0;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
 for(let j=0;j<150;j++){
  const C=[[1,0,5],[2,0,5],[4,0,5],[3,rand(6),6+rand(5)],[7,rand(9),9+rand(7)]];
  const R=[{c:rand(3),mask:3},{c:rand(3),mask:4}],T=[[rand(5)-2,rand(5)-2],[rand(5)-2,rand(5)-2]];
  const I=project(C,R,T,0,8);
  for(let k=0;k<=8;k++){let ok=false;for(let x=0;x<=5;x++)for(let y=0;y<=5;y++)for(let z=0;z<=5;z++){
   if(!l.matches(C,[x,y,z]))continue;
   if(R[0].c+x+y===T[0][0]+T[0][1]*k&&R[1].c+z===T[1][0]+T[1][1]*k)ok=true;
  }
  const b=I!==null&&k>=Number(I[0])&&k<=Number(I[1]);if(b!==ok)throw Error("projection mismatch");checks++;}
 }
 return checks;
}
function finiteFence(report){
 const out=[];
 for(const a of report){
  if(a.unknown.length)throw Error("incomplete report");
  const words=new Set();
  for(const h of a.hits){
   if(h.interval[1]===null||h.interval[0]!==h.interval[1])throw Error("not a singleton projection");
   const t=targets.find(t=>t.id===h.id),k=Number(h.interval[0]),xs=t.R.map(([b,s])=>b+s*k);
   let G=[2,0];for(let i=0;i<xs.length;i++)G=G.concat(Array(xs[i]).fill(3),i===xs.length-1?2:4);
   words.add(G.join(","));
  }
  if(!words.size){out.push({f:a.f,targets:0});continue;}
  const span=G=>G.reduce((s,g)=>s+g+1,0),max=Math.max(...[...words].map(w=>span(w.split(",").map(Number))));
  let G=[2,0,2],returns=0;
  while(span(G)<=max){
   if(words.has(G.join(",")))throw Error("authentic target "+a.f);
   const p=sym.direct(a.f,G);if(p.length!==1)throw Error("authentic halt or nondeterminism");
   if(span(p[0].G)<=span(G))throw Error("unexpected span");
   G=p[0].G;returns++;
  }
  out.push({f:a.f,targets:words.size,maxSpan:max,returns,endpointSpan:span(G)});
 }
 return out;
}
module.exports={runs,project,verifyCycle,drift,targets,cleanShapes,sweep,selftest,finiteFence};
if(require.main===module){
 const depth=Number(process.argv[2]||3),cap=Number(process.argv[3]||1200000),report=sweep(depth,cap);
 console.log(JSON.stringify({checks:selftest(),report,fence:finiteFence(report)},null,2));
}
