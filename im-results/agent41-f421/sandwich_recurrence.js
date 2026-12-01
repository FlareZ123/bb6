// Guarded exact sandwich-to-sandwich continuation for F421.
// Run: node sandwich_recurrence.js [maximum synthetic log2(B)]
const P=n=>[["10",n]],Q=n=>[["01",n]],Z=[["00",1n]],Eword=[["011",1n]],zero=[["0",1n]];
const cat=(...xs)=>xs.flat(),S2=i=>1n<<BigInt(i);
const row=(p,q,mark=true)=>({p,q,mark});
const min=(a,b)=>a<b?a:b;
function requireGuard(x,msg){if(!x)throw Error("guard: "+msg)}
function makeSandwich(V,N,S,E){
  const A=N.makeRecovery(S,E);
  const W=(a,b,cs,U=[])=>A.w(a,b,cs,U);
  const C=(cs)=>cs.map(r=>({...r,mark:false}));
  const M=(cs)=>cs.map(r=>({...r,mark:true}));
  const dec=cs=>cs.map(r=>row(r.p-1n,r.q));
  const tail=(xs,U)=>A.tailParts(xs,U);
  let edgeChecks=0,drainChecks=0,maxDrain=0n;
  function check(input,output,cost,returns){
    const e=E.createEngine();let x=e.parts(input),c=0n;
    for(let i=0;i<returns;i++){let t=e.principal(x);if(t.bad)throw Error("unexpected F1 in checked boundary");c+=t.cost;x=t.word}
    if(c!==cost||!e.equalParts(x,output))throw Error("boundary mismatch "+returns+" actual="+c+" expected="+cost);
    edgeChecks++;
  }
  // Exact all-marked terminal-deletion plan, in far-to-near order.
  // q>=1 (except optional farthest zero): first hit precedes all borrows.
  function drain(a,b,cs,validate=false,U=[]){
    requireGuard(a>=1n&&b>=2n,"leaders");
    let h=0n,ghost=0n,out=[];
    for(let i=0;i<cs.length;i++){
      const r=cs[i];requireGuard(r.mark&&r.p>=1n&&(r.q>=1n||i===0&&r.q===0n),"marked row "+i);
      const visits=min(r.p,2n*h+1n);
      requireGuard(r.p>visits||visits%2n===1n,"even terminal P at row "+i+" p="+r.p+" cap="+(2n*h+1n));
      const hits=(visits+1n)/2n;h+=hits;
      if(r.p===visits)ghost+=r.q+hits;
      else {out.push(row(r.p-visits,r.q+hits+ghost,false));ghost=0n}
    }
    const s=V.carryBlock(a,b,cs.slice().reverse(),h);
    requireGuard(s.rows.every(r=>!r.mark),"drain not clear");
    const z=V.normalize(s.b,s.rows);
    if(z.b!==b+h+ghost||z.rows.length!==out.length||z.rows.some((r,i)=>r.p!==out[out.length-1-i].p||r.q!==out[out.length-1-i].q))throw Error("drain endpoint mismatch");
    const result={a:a+2n*h,b:b+h+ghost,cs:out,h,cost:s.cost};
    if(h>maxDrain)maxDrain=h;
    if(validate&&h<=64n){check(W(a,b,cs,U),W(result.a,result.b,out,U),s.cost,Number(2n*h));drainChecks++}
    return result;
  }
  // Cross a clear list with terminal P^x; all ordinary Q runs >=2.
  function cross(b,cs,x){
    let p=x,out=[];
    for(const c of cs){out.push(row(c.q,p-1n));p=c.p}
    out.push(row(b,p-1n));return out;
  }
  function oddCost(a,ds,extra=0n){return 8n*a+13n+extra+ds.reduce((s,c)=>s+4n*c.p+8n*c.q+4n,0n)}
  function ensureClear(cs){requireGuard(cs.every(r=>!r.mark&&r.p>=2n&&r.q>=2n),"clear P/Q before crossing")}
  // Restore a zero-marked barrier to the unit clear separator.
  function restore(d,h,U,validate=false){
    const {a,b,cs}=d;ensureClear(cs);requireGuard(h>=1n,"barrier Q");
    const x=cs.length?cs[0].q:b,rest=cs.slice(1),ds=cs.length?cross(b,rest,cs[0].p):[];
    const D=S2(cs.length);
    requireGuard(ds.every((r,i)=>r.p>=2n*S2(i)&&r.q>=1n),"strict swapped drain");
    const suffix=cat(P(x),Eword,Q(h-1n),U);
    const cost1=oddCost(a,ds,4n*x);
    if(validate)check(W(a,b,cs,cat(Z,Q(h),U)),W(1n,a+1n,ds,suffix),cost1,1);
    const f=drain(1n,a+1n,ds,validate,suffix);
    requireGuard(f.cs.length===cs.length&&f.h===D-1n,"swapped drain strict");
    const out=cross(f.b,f.cs,x),cost2=oddCost(f.a,out);
    const expected=cs.map((r,i)=>row(r.p+S2(i)-1n,r.q-S2(i))).concat([row(a+D,b-D)]);
    if(out.length!==expected.length||out.some((r,i)=>r.p!==expected[i].p||r.q!==expected[i].q))throw Error("restore arithmetic mismatch");
    const res={a:1n,b:2n*D,near:out,h:h-1n,cost:cost1+f.cost+cost2};
    if(validate)check(W(f.a,f.b,f.cs,suffix),W(res.a,res.b,out,cat(P(1n),Q(res.h),U)),cost2,1);
    return res;
  }
  function carry(cs){
    let j=cs.length-1;while(j>=0&&!cs[j].mark)j--;
    requireGuard(j>=0,"no marked middle row");
    requireGuard(cs[j].p>=1n&&cs.slice(j+1).every(r=>r.p>=2n&&r.q>=2n),"middle carry");
    return {j,cs:cs.map((r,i)=>i<j?{...r}:row(r.p-1n,r.q+(i===j?1n:0n),i!==j))};
  }
  const ordinaryTail=(middle,Y,T)=>W(0n,0n,middle,cat(P(Y),T));
  const twistedTail=(middle,Y,T)=>{
    const r=middle[middle.length-1];
    requireGuard(r&&r.p>=2n&&Y>=2n,"twisted separators");
    return cat(P(1n),Q(r.p-1n),zero,r.mark?Z:[],Q(r.q),W(0n,0n,middle.slice(0,-1),cat(P(1n),zero,P(Y-1n),T)));
  };
  function firstRound(g,validate=false){
    requireGuard(g.h>=2n,"ordinary separator exhaustion");
    const U=ordinaryTail(g.middle,g.Y,g.T),suffix=cat(P(1n),Q(g.h),U);
    const d=drain(1n,g.b,g.near,validate,suffix);ensureClear(d.cs);
    const cf=carry(g.middle);
    const all=cat(d.cs.slice().reverse(),[row(1n,g.h,false)],g.middle.slice().reverse());
    const w=S.weakCarry(d.a,d.b,all),m=dec(d.cs),U1=ordinaryTail(cf.cs,g.Y,g.T);
    const barrier=cat(Z,Q(g.h),U1);
    if(validate)check(W(d.a,d.b,d.cs,suffix),W(d.a+2n,d.b+1n,m,barrier),w.cost,2);
    const f=drain(d.a+2n,d.b+1n,m,validate,barrier);
    const r=restore(f,g.h,U1,validate);
    return {...g,...r,middle:cf.cs,cost:g.cost+d.cost+w.cost+f.cost+r.cost};
  }
  // Drain a crossed list having one farthest short Q=0, then odd E
  // through its resulting Q=1 and the first bit of the next middle P.
  function shortRestore(a,b,J,middle,Y,T,validate=false){
    const m=middle[middle.length-1];requireGuard(m.p>=2n,"short crossing next P");
    requireGuard(J.length>0&&J[0].q===0n&&J[0].p>=3n&&J.every((r,i)=>r.p>=1n&&(i===0||r.q>=1n)),"guarded short drain");
    const U=W(0n,0n,middle,cat(P(1n),zero,P(Y-1n),T));
    const d=drain(a,b,J,validate,U);
    requireGuard(d.cs.length>0&&d.cs[0].q===1n&&d.cs[0].p>=2n&&d.cs.slice(1).every(r=>r.q>=2n),"short drain endpoint");
    const out=cross(d.b,d.cs.slice(1),d.cs[0].p),cost2=oddCost(d.a,out);
    if(validate)check(W(d.a,d.b,d.cs,U),W(1n,d.a+1n,out,twistedTail(middle,Y,T)),cost2,1);
    return {a:1n,b:d.a+1n,near:out,middle,Y,T,cost:d.cost+cost2};
  }
  // Switch from ordinary middle sweep to its rotated, twisted copy.
  function turn(g,validate=false){
    requireGuard(g.h>=2n&&g.Y>=2n&&g.middle.length>0&&g.middle.every((r,i)=>!r.mark&&r.p>=2n&&(i===0?r.q===1n:r.q>=2n)),"all-clear first middle");
    const U=ordinaryTail(g.middle,g.Y,g.T),suffix=cat(P(1n),Q(g.h),U);
    const d=drain(1n,g.b,g.near,validate,suffix);ensureClear(d.cs);
    const all=g.middle.slice(1).concat([row(1n,g.h,false)],d.cs);
    const ds=cross(d.b,all,g.middle[0].p),f=g.middle.length,F=ds.slice(0,f),J=ds.slice(f);
    const cost1=oddCost(d.a,ds),U1=W(0n,0n,F,cat(P(1n),zero,P(g.Y-1n),g.T));
    if(validate)check(W(d.a,d.b,d.cs,suffix),W(1n,d.a+1n,J,U1),cost1,1);
    const r=shortRestore(1n,d.a+1n,J,F,g.Y,g.T,validate);
    return {...r,cost:g.cost+d.cost+cost1+r.cost};
  }
  function secondRound(g,validate=false){
    const suffix=twistedTail(g.middle,g.Y,g.T);
    const d=drain(1n,g.b,g.near,validate,suffix);ensureClear(d.cs);
    const cf=carry(g.middle),h=g.middle[g.middle.length-1].p-1n;
    const J=cross(d.b,d.cs,1n);
    const qps=[];for(let i=g.middle.length-1;i>cf.j;i--)qps.push([g.middle[i].q,g.middle[i-1].p]);
    const cost1=oddCost(d.a,J,4n*h+qps.reduce((s,[q,p])=>s+8n*q+4n*p,0n));
    const U=W(0n,0n,cf.cs,cat(P(1n),zero,P(g.Y-1n),g.T));
    if(validate)check(W(d.a,d.b,d.cs,suffix),W(1n,d.a+1n,J,U),cost1,1);
    const r=shortRestore(1n,d.a+1n,J,cf.cs,g.Y,g.T,validate);
    return {...r,cost:g.cost+d.cost+cost1+r.cost};
  }
  // Second ordinary-tail decrement; exactly the same sandwich form again.
  function finish(g,xs,U,validate=false){
    const i=xs.findIndex(r=>r.mark);
    requireGuard(i>=0&&g.Y>=2n&&xs.every(r=>r.z>=2n&&r.r>=2n),"next secondary marker");
    requireGuard(g.middle.every(r=>!r.mark&&r.p>=2n&&r.q>=2n),"all-clear second middle");
    const d=drain(1n,g.b,g.near,validate,twistedTail(g.middle,g.Y,g.T));ensureClear(d.cs);
    function segs(b,cs,x){const out=[];for(const c of cs.slice().reverse()){out.push([b,c.p]);b=c.q}out.push([b,x]);return out}
    const h=g.middle[g.middle.length-1].p-1n;
    const ss=segs(d.b,d.cs,1n),ts=segs(g.middle[g.middle.length-1].q,g.middle.slice(0,-1),1n),us=xs.slice(0,i).map(r=>[r.z,r.r]);
    const target=xs[i],V0=cat(Q(target.z),P(target.r),tail(xs.slice(i+1),U));
    const r=A.twoBridge(d.a,ss,h,ts,g.Y-1n,us,V0,A.checker(false));
    const xsNew=xs.slice(0,i).map(r=>({...r,r:r.r-1n,mark:true})).concat([{...target,z:target.z+1n,mark:false}],xs.slice(i+1));
    const near=dec(d.cs),middle=ts.map(([p,q])=>row(p,q-1n)).reverse(),Y=g.Y-1n,T=tail(xsNew,U);
    const word=W(d.a+2n,d.b+1n,near,cat(Z,Q(h),ordinaryTail(middle,Y,T)));
    const e=E.createEngine();
    if(!e.equalParts(e.parts(r.input),W(d.a,d.b,d.cs,twistedTail(g.middle,g.Y,g.T)))||!e.equalParts(e.parts(r.output),word))throw Error("second decrement word mismatch");
    if(validate)check(r.input,word,r.cost,2);
    return {a:d.a+2n,b:d.b+1n,near,barrier:h,middle,tailP:Y,xs:xsNew,U,word,cost:g.cost+d.cost+r.cost};
  }
  function continueSandwich(post,limit=1024n,validate=false){
    const f=post.middle.length,K=S2(f)-1n;
    requireGuard(f>0&&K<=limit,"middle sweep limit");
    requireGuard(post.barrier>=2n*K+4n,"two-sweep separator budget");
    requireGuard(post.middle.every((r,i)=>r.mark&&r.p>=2n*S2(i)+1n&&(i===0?r.q===0n:r.q>=2n)),"middle full budget");
    const T=tail(post.xs,post.U),Y=post.tailP,U=ordinaryTail(post.middle,Y,T);
    let g,phase="initial",round=0n;
    try{
      const d=drain(post.a,post.b,post.near,validate,cat(Z,Q(post.barrier),U));
      const r=restore(d,post.barrier,U,validate);
      g={...r,middle:post.middle,Y,T,cost:post.cost+d.cost+r.cost};
      phase="first";
      for(round=0n;round<K;round++)g=firstRound(g,validate);
      phase="turn";g=turn(g,validate);
      phase="second";
      for(round=0n;round<K;round++)g=secondRound(g,validate);
      phase="finish";
      const p=finish(g,post.xs,post.U,validate);
      if(p.barrier!==post.barrier-2n*(K+1n)||p.tailP!==post.tailP-1n||p.middle.length!==f||p.middle.some((r,i)=>!r.mark||r.p!==post.middle[i].p-S2(i)||r.q!==post.middle[i].q))throw Error("affine middle endpoint mismatch");
      return {status:"decremented",K,post:p};
    }catch(e){if(!String(e).startsWith("Error: guard:"))throw e;return {status:"guard",phase,round,error:String(e),K}}
  }
  return {drain,restore,carry,firstRound,turn,shortRestore,secondRound,finish,continueSandwich,stats:()=>({edgeChecks,drainChecks,maxDrain:String(maxDrain)})};
}
function selftest(maxN=9){
  const V=require("./event_carry.js"),N=require("./ninth_obstruction_cross.js"),S=require("./saturated_barrier.js"),E=require("./frontier_slp.js");
  const A=N.makeRecovery(S,E),K=makeSandwich(V,N,S,E),out=[];
  for(let n=2;n<=maxN;n++){
    const B=S2(n),far=Array.from({length:n},(_,i)=>{const t=S2(i);return row(i>=2&&i%3===2?2n*t:8n*t+5n,2n+3n*t,false)}),near=[28n,8n,80n,96n,128n].map((p,i)=>row(p*B,7n+(5n*B<<BigInt(i)),false)),y=64n*B+19n,xs=[{z:7n,r:5n,mark:false},{z:3n,r:6n,mark:true},{z:8n,r:9n,mark:true}],U=[["1101011",1n]];
    let g=A.firstBoundary(far,row(2n*B-1n,5n*B+9n,false),near,128n*B-1n,192n*B+7n,48n*B+11n,y,A.tailParts(xs,U)),end=A.evaluateSweep(g),post=A.afterSweepTail(end,y,xs,U),z=K.continueSandwich(post,2048n,n<=8);
    out.push({n,K:z.K,status:z.status,phase:z.phase,round:z.round,error:z.error,tail:z.post?.xs,near:z.post?.near.length,clock:z.post?z.post.cost-post.cost:undefined});
  }
  return {cases:out,checks:K.stats()};
}
if(typeof module!=="undefined")module.exports={makeSandwich,selftest};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(selftest(Number(process.argv[2]||9)),(_,v)=>typeof v==="bigint"?String(v):v));
