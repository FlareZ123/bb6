"use strict";
const D=require("./mixed-dirty-clock.js"),P=require("./recursive-phase.js"),T=require("./credit-trace.js"),N=require("./nested-odd.js"),B=require("./borrowed-counters.js"),{step}=require("./test-mixed-dirty-clock.js");
function check(){
 let seed=134;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 let count=0,pts=0,ray=0,limits=0,cr=0,wraps=0,rank=[];
 for(let i=0;i<1800;i++){
  const f=D.variants[rand(9)],d=rand(7),G=i<900?N.join(...Array.from({length:d},()=>D.word(D.tags[rand(6)],BigInt(rand(20)),[])),i%11===0?D.lit("20"):[[2,1n]]):N.join(...Array.from({length:rand(22)},()=>[[rand(15),1n]])),credit=i%3===0?BigInt(rand(90)):null,limit=i%4===0?BigInt(rand(150)):null,stats=P.stat();stats.budget=10000;
  const z=P.solve(f,G,step,{credit,limit,stats});if(z.kind==="budget")throw Error("budget");
  let g=G,c=0n,gates={},j=0n,peak=1n-B.leading3(G);
  for(;j<=z.trace.r;j++){
   let p=z.trace.at(j);if(!D.eq([g,c,gates],[p.G,p.cost,p.gates]))throw Error(D.ser({i,j,f,G,z:z.kind,p,g,c,gates}));
   if(j===z.trace.r)break;
   const q=step(f,g);if(!q.G||N.classify(q.G)!=="odd")throw Error("early terminal");
   c+=BigInt(q.cost);g=q.G;gates=T.gatesAdd(gates,T.gatesOf(q));peak=peak>3n*(j+1n)+1n-B.leading3(g)?peak:3n*(j+1n)+1n-B.leading3(g);pts++;
  }
  if(z.peak!==peak)throw Error("peak");
  if(z.kind==="even"||z.kind==="halt"){const q=step(f,g);if(!D.eq(q,z.terminal))throw Error("terminal");}
  else if(z.kind==="ray"){if(!D.eq(B.shiftLead(g,-B.leading3(g)),[[2,1n],[0,1n]]))throw Error("ray");ray++}
  else if(z.kind==="limit"){if(j!==limit)throw Error("limit");limits++}
  else if(z.kind==="credit"){if(credit===null)throw Error("null credit");const m=credit-3n*j+B.leading3(g);if(m>0n){const q=step(f,g);if(!q.G||N.classify(q.G)!=="odd"||credit-3n*(j+1n)+B.leading3(q.G)>=0n)throw Error("credit stop")};cr++}
  count++;wraps+=stats.wraps;
 }
 let rayWrappers=0,maxRayCalls=0;
 for(const f of D.variants)for(const m of [0n,1n,2n,3n,10n**80n,10n**80n+1n]){
  let stats=P.stat();stats.budget=200;const z=P.solve(f,D.word("20",m,D.lit("20")),step,{stats}),w=P.rayWrapper(m);
  for(const k of Object.keys(w))if(!D.eq(w[k],z[k]))throw Error("ray wrapper "+D.ser({f,m,k,a:z[k],b:w[k]}));
  rayWrappers++;maxRayCalls=Math.max(maxRayCalls,stats.calls);
 }
 for(const n of ["odd-rank.js","odd-rank-extended.js"]){
  const R=require("./"+n),all=[[],...[0,1,2,4,5].flatMap(a=>[[a],...[0,1,2,3,4,5].map(b=>[a,b])])],rows=[];
  for(let k=1;k<=4;k++){let min=Infinity,at=null;for(const U of all){const d=R.rank([2,0,...Array(k).fill(3),...U])-R.rank(U);if(d<min){min=d;at=U}}rows.push({k,min,at})}
  rank.push({n,rows});
 }
 let large=[];
 for(const f of D.variants){let G=D.word("20",4n,D.word("4",9n+10n**80n,D.word("4",1n+10n**80n,D.lit("2")))),log=[];
  for(let i=0;i<16;i++){
   let stats=P.stat();stats.budget=30000;const z=P.solve(f,G,step,{stats});
   if(z.kind==="budget")throw Error("large stack budget");
   log.push({i,kind:z.kind,r:z.trace.r.toString(),peak:z.peak.toString(),calls:stats.calls,wraps:stats.wraps,depth:stats.depth});
   const M=z.kind==="ray"?10n**20n:i%3===2?z.peak/2n:z.peak+10n**80n;G=D.word("20",M,G);
  }
  large.push({f,last:log.at(-1),maxCalls:Math.max(...log.map(x=>x.calls))});
 }
 return {count,pts,ray,limits,cr,wraps,rank,rayWrappers,maxRayCalls,large};
}
if(require.main===module)console.log(D.ser(check()));
module.exports={check};
