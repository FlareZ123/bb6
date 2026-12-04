"use strict";
// Exact bounded-outer clean first-phase partition at arbitrary fixed depth.
// For depth three, DepthThreeFirstPhase.md supplies the unbounded complement.
const ex=require("./inverse-exact-range.js"),d=require("./depth-two-first-phase.js");
const K=16,empty={tr:[Array(K).fill(0)],acc:[false]};
function initial(M,depth){
 if(!Number.isSafeInteger(M)||M<0||!Number.isSafeInteger(depth)||depth<1)throw Error("bad domain");
 const tr=[],acc=[],st=(a=false)=>{tr.push(Array(K).fill(-1));acc.push(a);return tr.length-1};
 const s=st(),b=st();tr[s][2]=b;let a=st();tr[b][0]=a;
 const e=st(true);let q=st();
 for(let i=0;i<=M;i++){tr[a][4]=q;if(i<M){const n=st();tr[a][3]=n;a=n}}
 for(let i=1;i<=depth;i++){tr[q][3]=q;if(i===depth)tr[q][2]=e;else{let n=st();tr[q][4]=n;q=n}}
 const dead=st();for(let row of tr)for(let g=0;g<K;g++)if(row[g]<0)row[g]=dead;
 return ex.minimize({tr,acc});
}
const ray=ex.prefix([2,0],K);ray.tr[2]=Array(K).fill(3);
// Known finite first-even family: 20 3* 20 (DoubleRayWrapper.md).
// Removing it is essential: it has unbounded odd-phase length but never halts.
const safe=ex.prefix([2,0,2,0],K);safe.tr[2][3]=2;safe.tr[4]=Array(K).fill(5);
const stop=ex.union(ray,safe),notRay={tr:stop.tr,acc:stop.acc.map(x=>!x)};
function classify(f,M,depth=3,limit=5000){
 let a=initial(M,depth),A=d.machine(f),h=d.haltLanguage(f),max=0,levels=[];
 for(let i=0;i<limit&&!ex.empty(a);i++){
  let r=ex.inter(a,ray);a=ex.inter(a,notRay);levels.push({a,r});
  max=Math.max(max,a.tr.length);a=d.oddImage(A,a);
 }
 if(!ex.empty(a))throw Error("unexhausted");
 let H=empty,R=empty,maxBack=0;
 for(let i=levels.length-1;i>=0;i--){
  const {a,r}=levels[i];
  H=ex.union(ex.inter(a,h),d.oddPre(A,a,H));R=ex.union(r,d.oddPre(A,a,R));
  maxBack=Math.max(maxBack,H.tr.length,R.tr.length);
 }
 if(!ex.empty(ex.inter(H,R)))throw Error("nondisjoint");
 return {f,M,depth,rounds:levels.length,max,maxBack,H,R};
}
function cells({H,R,M,depth}){
 let out=[],count={halt:0,ray:0},max=Array(depth+1).fill(0),rays=Array(depth).fill(0);
 function walk(q,r,axis,xs){
  if(axis===depth){
   const kind=H.acc[H.tr[q][2]]?"halt":R.acc[R.tr[r][2]]?"ray":"even";
   if(kind!=="even"){count[kind]++;out.push({xs,kind});for(let i=0;i<xs.length;i++)max[i]=Math.max(max[i],xs[i][0]);for(let i=1;i<xs.length;i++)if(xs[i][1])rays[i-1]++;}
   return;
  }
  const seen=new Map();
  for(let i=0;;i++){
   const k=q+":"+r;if(seen.has(k)){if(seen.get(k)!==i-1)throw Error("nontrivial unary period");break}seen.set(k,i);
   const star=H.tr[q][3]===q&&R.tr[r][3]===r;
   walk(axis===depth-1?q:H.tr[q][4],axis===depth-1?r:R.tr[r][4],axis+1,xs.concat([[i,star]]));q=H.tr[q][3];r=R.tr[r][3];
  }
 }
 let h=H.tr[H.tr[0][2]][0],r=R.tr[R.tr[0][2]][0];
 for(let m=0;m<=M;m++){walk(H.tr[h][4],R.tr[r][4],0,[[m,false]]);h=H.tr[h][3];r=R.tr[r][3]}
 return {count,max,rays,cells:out};
}
function receipt(f,M,depth=3){
 const z=classify(f,M,depth),c=cells(z),{H,R,...rest}=z;
 return {...rest,haltStates:H.tr.length,rayStates:R.tr.length,...c};
}
module.exports={initial,classify,cells,receipt};
if(require.main===module){
 const f=process.argv[2]||"0RE",M=Number(process.argv[3]||(f==="1LC"?304:["0RB","1LA"].includes(f)?471:301));
 console.log(JSON.stringify(receipt(f,M,Number(process.argv[4]||3))));
}
