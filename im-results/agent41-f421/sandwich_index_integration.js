function integrationTest(require,maxN=13){
const V=require("./event_carry.js"),N=require("./ninth_obstruction_cross.js"),S=require("./saturated_barrier.js"),E=require("./frontier_slp.js"),K=require("./sandwich_recurrence.js").makeSandwich(V,N,S,E),A=N.makeRecovery(S,E),I=require("./sandwich_deadline_index.js"),D=require("./sandwich_dual_index.js");
const s=i=>1n<<BigInt(i),row=(p,q,mark=true)=>({p,q,mark});
const eq=(a,b)=>a.b===b.b&&a.near.length===b.near.length&&a.near.every((r,i)=>r.p===b.near[i].p&&r.q===b.near[i].q);
let seed=0xF421DD,rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
let firstCases=0,firstRounds=0,secondRounds=0,safeSecond=0,guardFails=0;
for(let c=0;c<160;c++){
  const n=1+rng(12),f=1+rng(5),H=s(f)-1n,near=Array.from({length:n},(_,i)=>row(i===0?3n*H+BigInt(6+rng(100)):rng(3)?BigInt(1+rng(120))*s(i)|1n:(3n*H+6n)*s(i)+2n,s(i)+BigInt(1+rng(100))));
  let g={a:1n,b:s(n),near,h:2n*H+4n,middle:Array.from({length:f},(_,i)=>row(4n*s(i)+9n,i?5n:0n)),Y:20n,T:[],cost:0n};
  const u=I.runPairedIndex(near,H);if(u.ix.failure)throw Error("first guard failed unexpectedly");
  for(let t=0n;t<H;t++){g=K.firstRound(g);firstRounds++}
  if(!eq(u,g))throw Error("first paired endpoint mismatch");
  const turn=I.turnFromFirst(u.near);g=K.turn(g);if(!eq(turn,g))throw Error("turn mismatch");
  const v=D.runDualIndex(g.near,g.b,H),w=D.runDualIndex(g.near,g.b,H,false);
  if((v.ix.failure?.t??null)!==(w.ix.failure?.t??null))throw Error("dual prefix certification mismatch");
  for(let t=1n;t<=H;t++){
    const step=D.dualStep(g.near,g.b);
    if(step.failure!==undefined){if(v.ix.failure?.t!==t)throw Error("dual first fail");guardFails++;break}
    g=K.secondRound(g);if(!eq(step,g))throw Error("dual source mismatch");
    secondRounds++;
    if(t===H){if(v.ix.failure||!eq(v,g))throw Error("dual paired endpoint");safeSecond++}
  }
  firstCases++;
}
const outputs=[];
for(let n=2;n<=maxN;n++){
 const B=s(n),F0=Array.from({length:n},(_,i)=>row(i>=2&&i%3===2?2n*s(i):8n*s(i)+5n,2n+3n*s(i),false)),near0=[28n,8n,80n,96n,128n].map((p,i)=>row(p*B,7n+(5n*B<<BigInt(i)),false)),y=64n*B+19n,xs=[{z:7n,r:5n,mark:false},{z:3n,r:6n,mark:true},{z:8n,r:9n,mark:true}],U=[["1101011",1n]];
 let g0=A.firstBoundary(F0,row(2n*B-1n,5n*B+9n,false),near0,128n*B-1n,192n*B+7n,48n*B+11n,y,A.tailParts(xs,U)),end=A.evaluateSweep(g0),post=A.afterSweepTail(end,y,xs,U),T=A.tailParts(post.xs,U),Y=post.tailP,F=post.middle,H=s(F.length)-1n;
 const initial=I.restorePaired(post.near,post.a,post.b),u=I.runPairedIndex(initial.near,H);
 if(u.ix.failure){outputs.push({n,H:Number(H),phase:"first",round:Number(u.ix.failure.t-1n),visits:u.ix.visits});continue}
 const Fa=F.map(({p,q},i)=>row(p-2n*s(i)+1n,q+s(i),false)),
       g=K.turn({a:1n,b:u.b,near:u.near,h:post.barrier-H-1n,middle:Fa,Y,T,cost:0n});
 if(!eq(I.turnFromFirst(u.near),g))throw Error("constructed turn");
 const v=D.runDualIndex(g.near,g.b,H),guard=D.runDualIndex(g.near,g.b,H,false);
 if((v.ix.failure?.t??null)!==(guard.ix.failure?.t??null))throw Error("constructed guard mismatch");
 if(v.ix.failure){outputs.push({n,H:Number(H),phase:"second",round:Number(v.ix.failure.t-1n),kind:v.ix.failure.kind,row:v.ix.failure.id,visits:u.ix.visits+v.ix.visits});continue}
 const Fb=g.middle.map(({p,q},i)=>row(p-2n*s(i)+1n,q+s(i),false));
 const z=K.finish({...g,...v,middle:Fb,cost:0n},post.xs,U);
 if(z.barrier!==post.barrier-2n*(H+1n)||z.tailP!==Y-1n||z.middle.some((r,i)=>r.p!==F[i].p-s(i)||r.q!==F[i].q||!r.mark))throw Error("constructed final endpoint");
 outputs.push({n,H:Number(H),phase:"complete",near:z.near.length,visits:u.ix.visits+v.ix.visits,dualGuardVisits:guard.ix.visits});
}
return {firstCases,firstRounds,secondRounds,safeSecond,guardFails,outputs};
}

function nestedAnalog(require,max=4096){
 const n=require("./nested_sweep.js").nestedExample(),A=require("./ninth_obstruction_cross.js").makeRecovery(require("./saturated_barrier.js"),require("./frontier_slp.js")),G=require("./gadget_credit.js"),I=require("./sandwich_deadline_index.js");
 let near=n.near,results=[];
 for(let t=1;t<=max;t++){
    const previous=near.length;near=A.gadgetScalar(near);
    if((t&(t-1))!==0||t===1)continue;
    const q=G.sandwichProjection(previous,near),P=q.near.map(r=>r.p),K=BigInt(t-1),
          r=I.restorePrefix(P);
    const coarse=P.filter((p,i)=>(i===0||p%2n===0n)&&p<(3n*K+2n)*(1n<<BigInt(i))+1n).length;
    if(r.failure!==undefined){results.push({t,width:P.length,coarse,restoreFailure:r.failure});continue}
    const out=I.runIndex(r.P,K,false),f=out.ix.failure;
    results.push({t,width:P.length,coarse,exactSafe:!f,firstFailure:f?Number(f.t):null,row:f?.id,kind:f?.kind,visits:out.ix.visits});
 }
 return results;
}

if(typeof module!=='undefined')module.exports={integrationTest,nestedAnalog};
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(process.argv[2]==='analog'?nestedAnalog(require,Number(process.argv[3]||4096)):integrationTest(require,Number(process.argv[2]||13)),(_,v)=>typeof v==='bigint'?String(v):v));
