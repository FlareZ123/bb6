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
function verifyCycle(f,cell){
 if(cell.S.join(",")!=="2,1,-1,2,0")return false;
 // For x>=2 in this long run, the selected five normalized branches
 // require exactly x>=2 (or weaker), decrement x twice and emit 6.
 let S=cell.S,M=[{c:0,mask:1}],C=new Map([[1,[2,Infinity]]]),lead={c:0,mask:0};
 for(let j=0;j<5;j++){
  const B=l.branches(f,S),valid=[];
  for(const e of B.edges){const D=new Map(C);let ok=true;for(const g of e.guards)if(!l.constrain(D,l.pull(g.e,M),g.lo,g.hi)){ok=false;break;}if(ok&&l.feasible(D))valid.push([e,D]);}
  if(valid.length!==1)return false;
  const [e,D]=valid[0];lead=plus(lead,l.pull(e.lead,M));M=e.map.map(q=>l.pull(q,M));S=e.S;C=D;
 }
 if(S.join(",")!==cell.S.join(",")||M.length!==1||M[0].c!==-2||M[0].mask!==1||lead.c!==6||lead.mask||C.size!==1||C.get(1)[0]!==2||C.get(1)[1]!==Infinity)return false;
 // Small terminal residues x=0,1. No 4 anywhere in the even result.
 for(const x of [0,1]){
  let G=[2,1,...Array(x+2).fill(3),2,0],done=false;
  for(let j=0;j<20;j++){const p=sym.direct(f,G)[0];if(!p)return false;G=p.G;if(!p.odd){done=true;if(G.includes(4))return false;break;}}
  if(!done)return false;
 }
 return true;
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
module.exports={runs,project,verifyCycle,targets,cleanShapes,sweep,selftest};
if(require.main===module)console.log(JSON.stringify({checks:selftest(),report:sweep(Number(process.argv[2]||2))},null,2));
