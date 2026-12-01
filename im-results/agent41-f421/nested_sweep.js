// Symbolic recovery beyond the nested even-terminal obstruction.
// Exact arithmetic; no 2^57-round replay or materialized near iterate.
const s=i=>1n<<BigInt(i);
const min=xs=>xs.reduce((a,b)=>a<b?a:b);
const need=(b,msg)=>{if(!b)throw Error(msg)};
const row=(p,q,mark=false)=>({p,q,mark});

// Generalizes NinthObstructionRecovery section 4 to any protected prefix d>=2.
function protectedSweep(g,d){
  const {a,b,near,far}=g,n=near.length,f=far.length;
  need(a===1n&&b===s(n)&&d>=2&&d<=n&&f>0,"leaders/width");
  need(near.every((c,i)=>c.mark&&(i===0?c.q===0n:c.q>=1n)),"near marks/Q");
  need(near.slice(0,d).every((c,i)=>c.p>=2n+2n*s(i)),"protected first round");
  need(near.slice(d).every((c,j)=>{let t=s(d+j);return (c.p+1n)%t===0n&&c.p+1n>=2n*t}),"normalized suffix");
  const H=min(near.slice(0,d).map((c,i)=>(c.p-2n)/s(i)-1n));
  const K=s(f)-1n;
  need(H>=K,"protected horizon");
  need(far.every((c,i)=>c.mark&&c.q>=2n&&c.p>=2n*s(i)),"far full budget");
  const F=far.map((c,i)=>row(c.p-2n*s(i)+1n,c.q+s(i)));
  return {K,H,d,nearInitial:near,nearRecurrence:"gadgetScalar",far:F,opaque:g.U,
    extraRound:H>=K+1n&&F.every(c=>c.p>=2n&&c.q>=2n)};
}

function nestedExample(){
  const V=require("./event_carry.js"),N=require("./ninth_obstruction_cross.js"),
    S=require("./saturated_barrier.js"),E=require("./frontier_slp.js"),
    K=require("./sandwich_recurrence.js"),B=require("./frontier_backward.js"),
    R=require("./frontier_pair_rle.js");
  const A=N.makeRecovery(S,E),r=R.makeRLE(B,V),k=K.makeSandwich(V,N,S,E);
  const n=8,B0=s(n),F0=Array.from({length:n},(_,i)=>{const t=s(i);return row(i>=2&&i%3===2?2n*t:8n*t+5n,2n+3n*t)}),
    near0=[28n,8n,80n,96n,128n].map((p,i)=>row(p*B0,7n+(5n*B0<<BigInt(i)))),
    y=64n*B0+19n,xs=[{z:7n,r:5n,mark:false},{z:3n,r:6n,mark:true},{z:8n,r:9n,mark:true}],U=[["1101011",1n]];
  const g0=A.firstBoundary(F0,row(2n*B0-1n,5n*B0+9n),near0,128n*B0-1n,192n*B0+7n,48n*B0+11n,y,A.tailParts(xs,U)),
    end=A.evaluateSweep(g0),post=A.afterSweepTail(end,y,xs,U),T=A.tailParts(post.xs,U),Y=post.tailP,F=post.middle,K0=s(F.length)-1n;
  let d=k.drain(post.a,post.b,post.near),g={...k.restore(d,post.barrier,[]),middle:F,Y,T,cost:0n};
  for(let i=0n;i<K0;i++)g=k.firstRound(g);
  g=k.turn(g);for(let i=0;i<18;i++)g=k.secondRound(g);
  let failed=false;try{k.secondRound(g)}catch(e){if(!String(e).includes("even terminal P at row 57"))throw e;failed=true}
  need(failed,"expected second-sweep obstruction");
  const t=g.middle.at(-1),suf=[["10",1n],["01",t.p-1n],["0",1n],...(t.mark?[["00",1n]]:[]),["01",t.q],...A.w(0n,0n,g.middle.slice(0,-1),[["10",1n],["0",1n],["10",Y-1n],...T])];
  let w=r.parts(A.w(1n,g.b,g.near,suf)),p=r.parts(T),clock=0n,trace=[];
  for(let j=0;j<12;j++){
    const i=w.len-p.len,z=r.step(w,i);need(!z.bad&&z.used<=i,"unexpected target");
    trace.push({kind:z.kind,k:z.k||null,cost:z.cost});clock+=z.cost;w=z.word;
    need(r.suffix(w,p),"original secondary tail changed");
  }
  const gp=r.parse(w,w.len-p.len),J=gp.rows.slice(0,11).reverse(),
    f=gp.rows.slice(11,gp.rows.findIndex(x=>!x.mark)).reverse();
  need(J.length===11&&f.length===57,"nested widths");
  const pre=r.parts(A.w(gp.a,gp.b,f.concat(J),[]),false),opaque=r.slice(w,pre.len);
  need(r.equal(r.slice(w,0n,pre.len),pre),"nested prefix");
  const cert=protectedSweep({a:gp.a,b:gp.b,near:J,far:f,U:r.raw(opaque)},10);
  need(cert.K===144115188075855871n&&cert.H===576460752303423485n&&cert.extraRound,"nested certificate");
  // For the next (K+1)-st crossing, realign the opaque suffix.
  const y2=1268n,pre2=r.parts([["10",1n],["0",1n],["10",y2-1n]],false);
  need(r.equal(r.slice(opaque,0n,pre2.len),pre2),"nested second bridge");
  const X=[{z:718n,r:505n,mark:false},{z:361n,r:384n,mark:false},{z:86n,r:64n,mark:true}],
    xp=r.parts(A.tailParts(X,[]),false),rest=r.slice(opaque,pre2.len);
  need(r.equal(r.slice(rest,0n,xp.len),xp),"nested regular tail");
  const tailRest=r.raw(r.slice(rest,xp.len)),Xnew=[{z:718n,r:504n,mark:true},{z:361n,r:383n,mark:true},{z:87n,r:64n,mark:false}];
  const Fnew=cert.far.map((c,i)=>row(c.q,i===0?0n:cert.far[i-1].p-1n,true)),
    barrier=cert.far.at(-1).p-1n;
  // All conclusions after the huge sweep are symbolic: no iterate is evaluated.
  return {status:"symbolic nested sweep and next crossing",synthetic:true,trace,clock,near:J,far:f,cert,
    nextSandwich:{barrier,middle:Fnew,tailP:y2-1n,xs:Xnew,U:tailRest,
      near:"dec(strict inner drain after shortDrain(gadgetScalar^K(J)))",
      separatorBudget:barrier>=2n*cert.K+4n,
      middleBudget:Fnew.every((c,i)=>c.p>=2n*s(i)+1n&&(i===0?c.q===0n:c.q>=2n))}};
}
if(typeof module!=="undefined")module.exports={protectedSweep,nestedExample};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(nestedExample(),(_,v)=>typeof v==="bigint"?String(v):v,2));
