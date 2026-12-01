// F421 exact recovery from the ninth-cycle odd-terminal obstruction.
// Public rows are far-to-near; opaque tape suffixes are RLE parts.
function makeRecovery(S,E){
  const row=(p,q,mark=false)=>({p,q,mark});
  const w=(a,b,cs,U)=>S.wordParts(a,b,cs.slice().reverse(),U);
  const F=(p,n)=>[[p,n]],P=n=>F("10",n),Q=n=>F("01",n),Z=F("00",1n),zero=F("0",1n);
  const cat=(...xs)=>xs.flat();
  function same(a,b){return a.length===b.length&&a.every((x,i)=>x.p===b[i].p&&x.q===b[i].q&&x.mark===b[i].mark)}
  function mergeClear(b,cs){
    let out=[];
    for(const c of cs.slice().reverse()){
      if(c.mark)throw Error("marked merge");
      if(c.p===0n){if(out.length)out[out.length-1].q+=c.q;else b+=c.q}
      else out.push({...c});
    }
    return {b,cs:out.reverse()};
  }
  function cross(b,x,cs){
    let p=x,out=[];
    for(const c of cs){out.push(row(c.q,p-1n,true));p=c.p}
    out.push(row(b,p-1n,true));return out;
  }
  function oddCost(a,ds,extra=0n){return 8n*a+13n+extra+ds.reduce((s,c)=>s+4n*c.p+8n*c.q+4n,0n)}
  // A normal carry is TWO even principal returns. An odd crossing is one
  // principal return (the SLP principal operation includes its six-step bounce).
  function checker(enabled,limit=4096){
    let returns=0,checks=0,skips=0,clock=0n,maxWork=0;
    function test(label,input,output,k,cost){
      if(!enabled)return;
      if(k>BigInt(limit)){skips++;return}
      const e=E.createEngine();let x=e.parts(input),c=0n;
      for(let i=0n;i<k;i++){let r=e.principal(x);if(r.bad)throw Error(label+": F1 at "+i);x=r.word;c+=r.cost;maxWork=Math.max(maxWork,r.work)}
      if(c!==cost||!e.equalParts(x,output))throw Error(label+": word/clock mismatch "+k+" actual="+c+" expected="+cost+" equal="+e.equalParts(x,output));
      returns+=Number(k);checks++;clock+=c;
    }
    return {test,stats:()=>({returns,checks,skips,clock:String(clock),maxWork})};
  }
  function fullDrain(a,b,cs,U,C){
    const k=(1n<<BigInt(cs.length))-1n;
    const r=S.safeBlock(a,b,cs.slice().reverse(),k),ds=r.rows.slice().reverse();
    if(ds.some(c=>c.mark||c.p===0n))throw Error("expected strict drain");
    C.test("full drain",w(a,b,cs,U),w(r.a,r.b,ds,U),2n*k,r.cost);
    return {a:r.a,b:r.b,cs:ds,cost:r.cost};
  }
  function oddE(a,b,cs,x,U,C){
    const ds=cross(b,x,cs),V=cat(P(1n),U),cost=oddCost(a,ds);
    C.test("odd E",w(a,b,cs,cat(P(x),F("011",1n),U)),w(1n,a+1n,ds,V),1n,cost);
    return {a:1n,b:a+1n,cs:ds,U:V,cost};
  }
  function oddD(a,b,cs,x,h,ts,U,C){
    const ds=cross(b,x,cs),tin=[],tout=[];
    let extra=4n*h;
    for(const [q,p] of ts){tin.push(...Q(q),...P(p));tout.push(...Z,...Q(q),...P(p-1n));extra+=8n*q+4n*p}
    const V=cat(P(h),tout,Q(1n),U),cost=oddCost(a,ds,extra);
    C.test("odd D",w(a,b,cs,cat(P(x),Q(h),zero,tin,Z,U)),w(1n,a+1n,ds,V),1n,cost);
    return {a:1n,b:a+1n,cs:ds,U:V,cost};
  }
  function firstBoundary(Far,W,Suf,a,b,x,y,U,C=checker(false)){
    const B=1n<<BigInt(Far.length),s=[28n,8n,80n,96n,128n].map(v=>v*B);
    if(Far.length<2||W.p!==2n*B-1n||a!==128n*B-1n||b<192n*B-1n||x<3n||y<2n||Suf.length!==5||Suf.some((c,i)=>c.p!==s[i])||Far.some((c,i)=>c.p!==2n*(1n<<BigInt(i))&&c.p<2n*(1n<<BigInt(i))+3n))throw Error("bad ninth frame");
    const cs=Far.concat([W],Suf);
    if(cs.some((c,i)=>c.mark||c.q<2n+(1n<<BigInt(i))))throw Error("bad ninth Q budget");
    let cost=0n;
    const near=cs.slice().reverse().concat([row(x,0n,true)]),tail=cat(P(y),U);
    let r=S.weakCarry(a,b,near);
    C.test("sFirst",S.wordParts(a,b,near,tail),S.wordParts(r.a,r.b,r.rows,tail),2n,r.cost);cost+=r.cost;
    const U0=cat(P(x-1n),Q(1n),P(y),U);
    let all=r.rows.slice(0,-1),aa=r.a,bb=r.b,k=64n*B-64n;
    let z=S.safeBlock(aa,bb,all,k-1n);
    C.test("before barrier",S.wordParts(aa,bb,all,U0),S.wordParts(z.a,z.b,z.rows,U0),2n*(k-1n),z.cost);cost+=z.cost;
    let e=S.weakCarry(z.a,z.b,z.rows);
    C.test("barrier creation",S.wordParts(z.a,z.b,z.rows,U0),S.wordParts(e.a,e.b,e.rows,U0),2n,e.cost);cost+=e.cost;
    const pre=e.rows.slice(0,5),bar=e.rows[5],rest=e.rows.slice(6).reverse();
    if(bar.p!==0n||!bar.mark||bar.q!==W.q+B-1n||!same(rest,Far.map((c,i)=>row(c.p-(2n<<BigInt(i)),c.q+(1n<<BigInt(i))))))throw Error("barrier endpoint");
    z=S.safeBlock(e.a,e.b,pre,31n);
    C.test("clear five",S.wordParts(e.a,e.b,e.rows,U0),S.wordParts(z.a,z.b,z.rows.concat([bar],rest.slice().reverse()),U0),62n,z.cost);cost+=z.cost;
    const u=[24n*B+2n,4n,64n*B+8n,64n*B+16n,64n*B+32n],v=Suf.map((c,i)=>c.q+((2n*B-1n)<<BigInt(i)));
    const clear=z.rows.slice().reverse();
    if(!same(clear,u.map((p,i)=>row(p,v[i])))||z.a!==256n*B-65n||z.b!==b+64n*B-32n)throw Error("clear near profile");
    const f=mergeClear(bar.q,rest),rr=f.b,Fclear=f.cs,V=w(0n,0n,Fclear,U0);
    const cross1=S.crossClear(z.a,z.b,z.rows,row(0n,rr,true),V);
    let ds=cross(z.b,u[0],clear.slice(1)),U1=cat(P(v[0]),Q(1n),P(rr-1n),F("1",1n),V);
    C.test("zero barrier crossing",S.wordParts(z.a,z.b,z.rows.concat([row(0n,rr,true)]),V),w(1n,z.a+1n,ds,U1),1n,cross1.cost);cost+=cross1.cost;
    const first=fullDrain(1n,z.a+1n,ds,U1,C);cost+=first.cost;
    let oe=oddE(first.a,first.b,first.cs,v[0],cat(zero,P(rr-2n),F("1",1n),V),C);cost+=oe.cost;
    const U2=cat(P(1n),Q(rr-1n),V),second=fullDrain(oe.a,oe.b,oe.cs,U2,C);cost+=second.cost;
    const expect=[24n*B+1n,2n,64n*B+4n,64n*B+8n,64n*B+16n,256n*B-96n];
    if(second.a!==127n||second.b!==127n||!same(second.cs,expect.map((p,i)=>row(p,i<5?v[i]:z.b))))throw Error("two-crossing endpoint");
    const newClear=Fclear.concat([row(1n,rr-1n)],second.cs),third=oddE(second.a,second.b,newClear,x-1n,cat(zero,P(y-1n),U),C);cost+=third.cost;
    const nearG=third.cs.slice(-7),farG=third.cs.slice(0,-7);
    const want=[0n,24n*B,1n,64n*B+3n,64n*B+7n,64n*B+15n,256n*B-97n];
    if(third.a!==1n||third.b!==128n||nearG.some((c,i)=>c.q!==want[i]||!c.mark))throw Error("gadget profile");
    return {a:1n,b:128n,near:nearG,far:farG,U:third.U,cost,B,stats:C.stats()};
  }
  // 2^n-1 carries on full-budget marked rows. Farthest q=0 receives
  // exactly one terminal hit; every other q>=1 is hit before its first borrow.
  function shortDrain(a,b,cs,U,C){
    const n=cs.length,k=(1n<<BigInt(n))-1n;
    if(cs.some((c,i)=>!c.mark||c.p<(2n<<BigInt(i))-1n||i===0&&c.q!==0n||i>0&&c.q===0n))throw Error("bad short-Q guard");
    let K=k,cost=k*(8n*a+8n*b+16n)+12n*k*(k-1n),out=[];
    for(const c of cs.slice().reverse()){
      const v=K,h=(v+1n)/2n,L=v-h,next=K-h,T=x=>x*(x-1n)/2n;
      cost+=4n*(v*c.p-T(v))+8n*(next*c.q+T(L)+L);
      out.push(row(c.p-v,c.q+h));K=next;
    }
    if(K!==0n||out[out.length-1].q!==1n||out[out.length-1].p<1n)throw Error("bad short endpoint");
    const res={a:a+2n*k,b:b+k,cs:out.reverse(),cost};
    C.test("short drain",w(a,b,cs,U),w(res.a,res.b,res.cs,U),2n*k,cost);
    return res;
  }
  // One gadget round acts on the far suffix exactly like one binary carry.
  function gadgetRound(g,C=checker(false)){
    const {a,b,near,far,U}=g;if(!far.length)throw Error("no represented far target");
    let cost=0n;
    const d=shortDrain(a,b,near,w(0n,0n,far,U),C);cost+=d.cost;
    const q=d.cs[0];if(q.p<1n||q.q!==1n)throw Error("not short Q");
    const mc=mergeClear(d.b,d.cs.slice(1)),tail=far[far.length-1];
    if(tail.p<2n)throw Error("far bridge exhausted");
    const suffix=far.slice(0,-1),after=cat(tail.mark?Z:[],Q(tail.q),w(0n,0n,suffix,U));
    const e=oddE(d.a,mc.b,mc.cs,q.p,cat(zero,P(tail.p-1n),after),C);cost+=e.cost;
    const ee=cat(P(1n),Q(tail.p-1n),zero,after);
    const f=fullDrain(e.a,e.b,e.cs,ee,C);cost+=f.cost;
    let ts=[],rem=far.slice().reverse(),target=rem.findIndex(c=>c.mark);
    if(target<0)throw Error("no far mark");
    const c=rem[target];if(c.p<1n||rem.slice(0,target).some(r=>r.p<1n||r.q<2n))throw Error("bad far carry");
    if(target>0){for(let i=0;i<target;i++)ts.push([rem[i].q,rem[i+1].p]);}
    const rest=cat(Q(c.q),w(0n,0n,rem.slice(target+1).reverse(),U));
    const h=oddD(f.a,f.b,f.cs,1n,tail.p-1n,ts,rest,C);cost+=h.cost;
    const farNew=rem.slice(0,target).map(r=>row(r.p-1n,r.q,true)).concat([row(c.p-1n,c.q+1n,false)],rem.slice(target+1)).reverse();
    const x=E.createEngine();if(!x.equalParts(x.parts(h.U),w(0n,0n,farNew,U)))throw Error("far carry mismatch");
    return {...g,a:h.a,b:h.b,near:h.cs,far:farNew,cost:g.cost+cost,stats:C.stats()};
  }
  // Pure arithmetic projection of one gadget round; independent of word operations.
  // Does not evaluate the far carry or claim the opaque suffix can be crossed.
  function gadgetScalar(cs){
    const n=cs.length, s=i=>1n<<BigInt(i);
    if(!n||cs[0].q!==0n)throw Error("bad farthest short-Q row");
    let ids=[],Qbar=[],bbar=2n*s(n)-1n,carry=0n;
    for(let i=0;i<n;i++){
      const c=cs[i],r=c.p-2n*s(i)+1n;
      if(!c.mark||r<0n||(i>0&&c.q<1n))throw Error("bad short-drain guard");
      if(r===0n){carry+=c.q+s(i);continue}
      if(r<3n)throw Error("short surviving P");
      ids.push(i);Qbar.push(carry+c.q+s(i));carry=0n;
    }
    bbar+=carry;
    if(ids[0]!==0||Qbar[0]!==1n)throw Error("farthest row must survive");
    const m=ids.length;
    return ids.map((i,j)=>row(cs[i].p-2n*s(i)+s(j),Qbar[j]-s(j),true))
      .concat([row(2n*s(n)+s(m)-1n,bbar-s(m),true)]);
  }
  // Sufficient arithmetic certificate for the COMPLETE marked far sweep.
  // The near list is a symbolic iterate, not evaluated when K is astronomical.
  function sweepCertificate(g){
    const {near,far,B}=g;
    if(g.a!==1n||g.b!==128n||near.length!==7||B<4n||near[6].p!==127n||
       near[0].q!==0n||near.slice(1).some(c=>c.q<1n)||near.some(c=>!c.mark))throw Error("bad initial gadget");
    for(let i=0;i<6;i++)if(near[i].p<2n+(1n<<BigInt(i))*(4n*B-1n))throw Error("insufficient protected row budget");
    const K=(1n<<BigInt(far.length))-1n;
    if(!far.length||K>2n*B-1n||far.some((c,i)=>!c.mark||c.q<2n||c.p<(2n<<BigInt(i))))throw Error("bad far sweep budget");
    const endpoint=far.map((c,i)=>row(c.p-(2n<<BigInt(i))+1n,c.q+(1n<<BigInt(i))));
    return {rounds:K,nearSafeThrough:4n*B-2n,far:endpoint,nearInitial:near,nearRecurrence:"gadgetScalar",opaque:g.U};
  }
  function evaluateSweep(g,maxRounds=4096n){
    const cert=sweepCertificate(g);if(cert.rounds>maxRounds)throw Error("symbolic sweep exceeds evaluation cap");
    const C=checker(false);
    for(let i=0n;i<cert.rounds;i++){
      const scalar=gadgetScalar(g.near);
      g=gadgetRound(g,C);
      if(!same(scalar,g.near)||g.b!==(1n<<BigInt(g.near.length)))throw Error("gadget scalar mismatch");
    }
    if(!same(cert.far,g.far))throw Error("far sweep mismatch");
    return g;
  }
  // Two bridge blocks toggle pairing alignment twice, restoring even D.
  function segments(b,cs,x){
    let out=[];
    for(const c of cs.slice().reverse()){out.push([b,c.p]);b=c.q}
    out.push([b,x]);return out;
  }
  const inSeg=ss=>ss.flatMap(([q,p])=>cat(Q(q),P(p)));
  const outSeg=ss=>ss.flatMap(([q,p])=>cat(Z,Q(q),P(p-1n)));
  const oddSeg=ss=>ss.flatMap(([q,p])=>cat(P(q),Z,Q(p-1n)));
  const rcost=ss=>ss.reduce((s,[q,p])=>s+8n*q+4n*p,0n);
  const ocost=ss=>ss.reduce((s,[q,p])=>s+4n*q+8n*p-4n,0n);
  function twoBridge(a,ss,h1,ts,h2,us,U,C){
    if(h1<1n||h2<1n||ss.concat(ts,us).some(([q,p])=>q<2n||p<1n))throw Error("bad two-bridge guard");
    const input=cat(P(a),inSeg(ss),Q(h1),zero,inSeg(ts),Q(h2),zero,inSeg(us),Z,U);
    const output=cat(P(a+2n),Q(1n),outSeg(ss).slice(1),Z,Q(h1),oddSeg(ts),P(h2),outSeg(us),Q(1n),U);
    // outSeg(ss) begins Z; the second return removes that Z and inserts Q.
    const cost=8n*a+20n+rcost(ss)+8n*h1+ocost(ts)+4n*h2+rcost(us);
    C.test("two-bridge D and bounce",input,output,2n,cost);
    return {input,output,cost};
  }
  function tailParts(xs,U){
    return cat(xs.flatMap(c=>cat(c.mark?Z:[],Q(c.z),P(c.r))),U);
  }
  // With the represented far marks cleared, the next gadget round consumes
  // one marker of the ORIGINAL secondary tail, via a double bridge.
  function afterSweepTail(g,y,xs,U,C=checker(false)){
    const {a,b,near,far}=g;
    if(!far.length||far.some(c=>c.mark||c.p<2n||c.q<2n)||y<2n||
       xs.some(c=>c.z<2n||c.r<2n))throw Error("bad post-sweep frame");
    const idx=xs.findIndex(c=>c.mark);if(idx<0)throw Error("no tail marker");
    const engine=E.createEngine(),eq=(ps,qs)=>engine.equalParts(engine.parts(ps),qs);
    if(!eq(g.U,cat(P(1n),zero,P(y-1n),tailParts(xs,U))))throw Error("opaque suffix mismatch");
    const d=shortDrain(a,b,near,w(0n,0n,far,g.U),C);
    const q=d.cs[0],mc=mergeClear(d.b,d.cs.slice(1)),sep=far[far.length-1];
    if(q.p<3n||mc.cs.some(c=>c.p<3n))throw Error("short surviving P");
    const after=cat(Q(sep.q),w(0n,0n,far.slice(0,-1),g.U));
    const e=oddE(d.a,mc.b,mc.cs,q.p,cat(zero,P(sep.p-1n),after),C);
    const f=fullDrain(e.a,e.b,e.cs,cat(P(1n),Q(sep.p-1n),zero,after),C);
    const rem=far.slice().reverse(),ts=rem.map((c,i)=>[c.q,i+1<rem.length?rem[i+1].p:1n]);
    const lo=xs.slice(0,idx),target=xs[idx],hi=xs.slice(idx+1);
    const ss=segments(f.b,f.cs,1n),us=lo.map(c=>[c.z,c.r]);
    const V=cat(Q(target.z),P(target.r),tailParts(hi,U));
    const h=twoBridge(f.a,ss,sep.p-1n,ts,y-1n,us,V,C);
    if(!eq(w(f.a,f.b,f.cs,cat(P(1n),Q(sep.p-1n),zero,after)),h.input))throw Error("two-bridge input mismatch");
    const nearNew=f.cs.map(c=>row(c.p-1n,c.q,true));
    const middle=ts.map(([p,q])=>row(p,q-1n,true)).reverse();
    const xsNew=lo.map(c=>({...c,r:c.r-1n,mark:true})).concat([{...target,z:target.z+1n,mark:false}],hi);
    const farNew=cat(w(0n,0n,middle,cat(P(y-1n),tailParts(xsNew,U))));
    const expected=cat(w(f.a+2n,f.b+1n,nearNew,cat(Z,Q(sep.p-1n),farNew)));
    if(!eq(h.output,expected))throw Error("two-bridge endpoint mismatch");
    return {a:f.a+2n,b:f.b+1n,near:nearNew,barrier:sep.p-1n,middle,tailP:y-1n,xs:xsNew,U,word:expected,cost:g.cost+d.cost+e.cost+f.cost+h.cost,stats:C.stats()};
  }
  return {firstBoundary,gadgetRound,shortDrain,checker,w,row,gadgetScalar,sweepCertificate,evaluateSweep,twoBridge,tailParts,afterSweepTail};
}
function verify(S,E){
  const A=makeRecovery(S,E),{row}=A;
  let cases=0,returns=0,checks=0,skips=0,rounds=0,maxWidth=0,fullSweeps=0,sweepRounds=0,maxSymbolicBits=0,tailCrossings=0;
  for(const n of [2,3,4,8,24,64]){
    const B=1n<<BigInt(n),far=Array.from({length:n},(_,i)=>{const t=1n<<BigInt(i);return row(i>=2&&i%3===2?2n*t:8n*t+5n,2n+3n*t)});
    const near=[28n,8n,80n,96n,128n].map((p,i)=>row(p*B,7n+(5n*B<<BigInt(i))));
    const C=A.checker(true,2048),y=64n*B+19n,xs=[{z:7n,r:5n,mark:false},{z:3n,r:6n,mark:true},{z:8n,r:9n,mark:true}],U=[["1101011",1n]];
    let g=A.firstBoundary(far,row(2n*B-1n,5n*B+9n),near,128n*B-1n,192n*B+7n,48n*B+11n,y,A.tailParts(xs,U),C);
    const cert=A.sweepCertificate(g);maxSymbolicBits=Math.max(maxSymbolicBits,cert.rounds.toString(2).length);
    if(n<=8){const end=A.evaluateSweep(g);fullSweeps++;sweepRounds+=Number(cert.rounds);maxWidth=Math.max(maxWidth,end.near.length);A.afterSweepTail(end,y,xs,U,C);tailCrossings++}
    for(let i=0;i<2;i++){const scalar=A.gadgetScalar(g.near);g=A.gadgetRound(g,C);if(scalar.some((c,j)=>c.p!==g.near[j].p||c.q!==g.near[j].q))throw Error('scalar mismatch');rounds++;maxWidth=Math.max(maxWidth,g.near.length)}
    const z=C.stats();cases++;returns+=z.returns;checks+=z.checks;skips+=z.skips;
  }
  return {cases,returns,checks,skips,rounds,maxWidth,fullSweeps,sweepRounds,maxSymbolicBits,tailCrossings};
}
if(typeof module!=="undefined")module.exports={makeRecovery,verify};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(require("./saturated_barrier.js"),require("./frontier_slp.js"))));
