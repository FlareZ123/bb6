"use strict";
// A genuinely doubly-underfunded dirty cylinder, and its all-time root exclusion.
const A=require("./three-counter-affine.js"),L=require("./laminar-odd-phase.js"),I=require("./inverse-even.js"),R=require("./inverse-exact-range.js"),D=require("./mixed-dirty-clock.js"),P=require("./general-credit-lift.js"),{step}=require("./test-mixed-dirty-clock.js"),{direct}=require("./test-general-credit-lift.js");
const prefix=[2,0,...Array(19).fill(3),2,0,3,3,3,3,4,3];
const expand=w=>w.flatMap(([g,a])=>Array(a[0]).fill(g));
function haltPrefix(){
 const q=A.trace(A.word(prefix),100);
 if(q.kind!=="halt"||q.r!==55||q.even!==0||q.c[0]!==21088||q.c.slice(1).some(Boolean)||JSON.stringify(expand(q.P))!==JSON.stringify([...Array(67).fill(3),1,0,2]))throw Error("prefix certificate");
 let peak=0,last=0;
 const trace=q.states.map((w,j)=>{const a=A.step(w),ell=w[0]?.[0]===3?w[0][1][0]:0;peak=Math.max(peak,3*j+1-ell);last=ell;return {j,ell,word:expand(w).slice(ell),kind:a.kind,cost:a.c[0]}});
 if(peak!==99||last!==67||trace.at(-1).cost!==271)throw Error("prefix clock");
 return {r:q.r,cost:q.c[0],peak,lastLeading:last,terminalCost:271,trace};
}
function sweep(){
 const out=[];
 for(const f of D.variants){
  const t=L.threshold(f),r={f,nodes:0,even:0,halt:0,maxDepth:0};
  for(let m=0;m<25;m++)for(let tail=1;tail<=t;tail++){
   const S=[2,0,...Array(m).fill(3),2,0,3,3,3,3,4,-1,4,...(tail<t?Array(tail).fill(3):[-1]),2],bounds=[[9-t,null],...(tail===t?[[0,null]]:[])];
   const q=L.solve(f,S,{bounds,cap:100000});
   if(q.cap.length||q.cycle.length||q.ray.length||!q.even.length&&m!==19)throw Error("incomplete partition "+f+"/"+m+"/"+tail);
   if(m===19){if(q.even.length||q.halt.length!==1||q.halt[0].d!==55||q.halt[0].L.c!==67||q.halt[0].L.mask!==0)throw Error("halt cell");}
   else if(q.halt.length)throw Error("unexpected halt");
   r.nodes+=q.nodes;r.even+=q.even.length;r.halt+=q.halt.length;r.maxDepth=Math.max(r.maxDepth,q.maxDepth);
  }
  out.push(r);
 }
 return out;
}
function ancestry(f,p=prefix,cap=22,loopAt=null){
 const exact=R.variants.includes(f),A=exact?R.build(f):I.build(f),K=A.T[0].length;
 let X=R.union(R.prefix([2,0],K),R.prefix([3],K));
 const B=R.prefix(p,K),root=R.prefix([2,0,2],K);root.tr[3]=Array(K).fill(4);
 if(loopAt!==null)B.tr[loopAt][3]=loopAt;
 for(let d=0;d<=cap;d++){
  if(R.empty(R.inter(X,B)))return {f,exact,depth:d,states:X.tr.length,excluded:true};
  if(d<cap)X=R.inter(X,R.union(root,R.image(A,X)));
 }
 return {f,exact,depth:cap,states:X.tr.length,excluded:false};
}
function check(){
 const h=haltPrefix(),partition=sweep(),exclusion=D.variants.map(f=>ancestry(f));
 if(exclusion.some(x=>!x.excluded))throw Error("root exclusion");
 let funded=0,liftChecks=0,arbitrarySuffix=0;
 for(const f of D.variants){
  for(const s of [0n,1n,10n**60n])for(const t of [0n,1n,10n**60n]){
   const V=D.withSlacks(["4","4"],[s,t]),z=D.firstEvent(f,4n,V,step);
   if(z.kind!=="even"||P.oddCount(z)!==17n||z.peak!==25n||z.lastLeading!==29n+s)throw Error("child profile");
   if(P.liftFinite("20",25n,z)?.kind!=="even")throw Error("funded complement");funded++;
  }
  for(const W of [[],[[2,1n]],[[3,12n],[4,2n]],[[0,1n],[1,1n],[17,1n]]]){
   const U=D.word("20",19n,D.word("20",4n,[[4,1n],[3,1n],...W])),z=direct(f,U);
   if(z.kind!=="halt"||z.n!==55n||z.cost!==21088n||z.peak!==99n||z.lastLeading!==67n||Object.keys(z.gates).length)throw Error("independent prefix replay");
   arbitrarySuffix++;
   for(const m of [99n,103n]){
    const a=direct(f,D.word("20",m,U));
    if(a.kind!=="halt"||a.n!==278n||a.cost!==446720n+554n*m||a.peak!==502n)throw Error("independent wrapper replay");liftChecks++;
   }
  }
 }
 return {halt:{...h,trace:undefined},partition,exclusion,funded,liftChecks,arbitrarySuffix};
}
if(require.main===module)console.log(JSON.stringify(check(),null,2));
module.exports={prefix,haltPrefix,sweep,ancestry,check};
