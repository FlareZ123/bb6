"use strict";
// Exact five-rank word response, selected carry-rank and mass queries.
function makeRankOracle() {
  const memo = new WeakMap();
  let builds=0;
  const id=[0,1,2,3,4], z=[0n,0n,0n,0n,0n];
  const get=(w,L)=>memo.get(w)?.get(L);
  function put(w,L,a) {let m=memo.get(w);if(!m){m=new Map();memo.set(w,m)}m.set(L,a);builds++;}
  function summary(w,L) {
    L=BigInt(L);if(L<2n)throw Error("ordinary envelope minimum <2");
    const stack=[[w,L]];
    while(stack.length){
      const [v,l]=stack[stack.length-1];
      if(get(v,l)){stack.pop();continue}
      if(v.type===0){
        if(v.add<0n)throw Error("negative passive mass");
        put(v,l,{end:l+v.add,perm:id,count:z,mass:v.add,n:0n});
      }else if(v.type===1){
        if(v.k < -2n)throw Error("negative natural carry");
        const p=Number((l+v.k)%2n),end=(l+v.k+1n)/2n+2n;
        put(v,l,{end,perm:id.map(r=>(3*r+2*p)%5),count:id.map(r=>BigInt((r+p)%2===0)),mass:v.k+6n,n:1n});
      }else if(v.type===2){
        const a=get(v.a,l);
        if(!a){stack.push([v.a,l]);continue}
        const b=get(v.b,a.end);
        if(!b){stack.push([v.b,a.end]);continue}
        put(v,l,{end:b.end,perm:a.perm.map(r=>b.perm[r]),count:a.count.map((c,r)=>c+b.count[a.perm[r]]),mass:a.mass+b.mass,n:a.n+b.n});
      }else throw Error("unknown word node");
      stack.pop();
    }
    return get(w,L);
  }
  const endState=(s,r)=>s.end+BigInt(s.perm[r]);
  const outMass=(s,L,r)=>s.mass+L+BigInt(r)-endState(s,r);
  function carryAt(w,L,r,i) {
    L=BigInt(L);i=BigInt(i);
    const s=summary(w,L);if(i<0n||i>=s.count[r])throw Error("output carry index");
    let offset=0n,emitted=0n;
    while(w.type===2){
      const a=summary(w.a,L);
      if(i<a.count[r])w=w.a;
      else{
        i-=a.count[r];offset+=a.n;emitted+=outMass(a,L,r);
        r=a.perm[r];L=a.end;w=w.b;
      }
    }
    const a=summary(w,L);
    if(w.type!==1||a.count[r]!==1n||i!==0n)throw Error("rank select invariant");
    return {inputRank:offset,mass:emitted+outMass(a,L,r),post:endState(a,r)};
  }
  function seekMass(w,L,r,target){
    L=BigInt(L);target=BigInt(target);
    const s=summary(w,L);
    if(target<=0n||target>outMass(s,L,r)||s.count[r]===0n)return null;
    let offset=0n,emitted=0n;
    while(w.type===2){
      const a=summary(w.a,L),m=outMass(a,L,r);
      if(target<=m)w=w.a;
      else{
        target-=m;emitted+=m;offset+=a.n;
        r=a.perm[r];L=a.end;w=w.b;
      }
      if(summary(w,L).count[r]===0n)return null;
    }
    const a=summary(w,L);
    return w.type===1&&a.count[r]===1n&&target===outMass(a,L,r)?
      {inputRank:offset,mass:emitted+target,post:endState(a,r)}:null;
  }
  function lowerFixed(w){
    let L=2n;
    if(summary(w,L).n===0n)throw Error("period has no active input");
    for(;;){
      const y=summary(w,L).end;
      if(y===L)return L;
      if(y<L)throw Error("lower-envelope iteration not monotone");
      L=y;
    }
  }
  const isPow=x=>x>0n&&(x&(x-1n))===0n;
  const nextPow=x=>x<1n?1n:1n<<BigInt(x.toString(2).length);
  const floor=(x,d)=>x>=0n?x/d:-((-x+d-1n)/d);
  function finite(w,L,r,base) {
    L=BigInt(L);base=BigInt(base);if(base < -1n)throw Error("invalid hypothetical upper mass");
    const s=summary(w,L),m=outMass(s,L,r);let queries=0;
    for(let p=nextPow(base);p<=base+m;p*=2n){
      queries++;const q=seekMass(w,L,r,p-base);
      if(q)return {safe:false,gate:p,witness:q,queries};
    }
    return {safe:true,queries};
  }
  function cycle(w,L,r,base,budget=100000){
    L=BigInt(L);base=BigInt(base);budget=BigInt(budget);
    const s=summary(w,L);
    if(s.end!==L||s.n===0n||base< -1n)throw Error("not a returning ordinary envelope");
    const ranks=[];let u=r;
    do {ranks.push(u);u=s.perm[u];if(ranks.length>5)throw Error("rank permutation");}while(u!==r);
    const masses=ranks.map(v=>outMass(s,L,v));
    const total=masses.reduce((a,b)=>a+b,0n);
    const count=ranks.reduce((a,v)=>a+s.count[v],0n);
    if(total!==BigInt(ranks.length)*s.mass)throw Error("cycle flux mismatch");
    let D=1n,five=total;
    while(five%2n===0n){D*=2n;five/=2n}
    let f=five;while(f%5n===0n)f/=5n;
    if(f!==1n)throw Error("period mass not 2^a 5^b");
    let queries=0n;
    const eligible=q=>q>0n&&q%D===0n&&(five===1n||q%5n!==0n);
    function locate(t){
      let m0=0n,j0=0n;
      for(let j=0;j<ranks.length;j++){
        if(t<=masses[j]){
          const q=seekMass(w,L,ranks[j],t);
          return q?{inputRank:j0+q.inputRank,mass:m0+q.mass,post:q.post}:null;
        }
        t-=masses[j];m0+=masses[j];j0+=s.n;
      }
      return null;
    }
    const info={cycle:ranks.length,total,count,D,five};
    if(count===0n)return {...info,status:"safe",queries};
    // A selected carry phase is sufficient for the complete arithmetic test:
    // small powers occur in the first period; large ones iff eligible(q).
    if(count<five&&count<=budget){
      let m0=0n,j0=0n;
      for(let j=0;j<ranks.length;j++){
        for(let i=0n;i<s.count[ranks[j]];i++){
          queries++;const q=carryAt(w,L,ranks[j],i),gate=base+m0+q.mass;
          if(isPow(gate)||eligible(gate))return {...info,status:"possible",kind:eligible(gate)?"infinite":"small",gate,queries,witness:{inputRank:j0+q.inputRank,mass:m0+q.mass,post:q.post}};
        }
        m0+=masses[j];j0+=s.n;
      }
      return {...info,status:"safe",queries};
    }
    if(five>budget)return {...info,status:"budget",queries};
    for(let p=nextPow(base);p<D&&p<=base+total;p*=2n){
      if(++queries>budget)return {...info,status:"budget",queries};
      const q=locate(p-base);
      if(q)return {...info,status:"possible",kind:"small",gate:p,queries,witness:q};
    }
    for(let h=(floor(base,D)+1n)*D;h<=base+total;h+=D){
      if(!eligible(h))continue;
      if(++queries>budget)return {...info,status:"budget",queries};
      const q=locate(h-base);
      if(q)return {...info,status:"possible",kind:"infinite",gate:h,queries,witness:q};
    }
    return {...info,status:"safe",queries};
  }
  // Frozen-depth exact selected-response audit from an arbitrary state.
  // A finite prefix/period transient is checked literally by mass seek;
  // the eventual selected cycle is checked by the full 2^a*5^b criterion.
  function frozen(p,w,x,z0,budget=100000){
    x=BigInt(x);z0=BigInt(z0);
    let base=z0-x-2n,prior=finite(p,x,0,base);
    if(!prior.safe)return {stage:"prefix",...prior};
    const a=summary(p,x);base+=outMass(a,x,0);x=endState(a,0);
    if(summary(w,x).n===0n)return {stage:"quiet",status:"safe"};
    const L=lowerFixed(w),seen=new Set();let transient=0;
    while(x<L||x>L+4n){
      if(x===L+5n&&summary(w,L+1n).end===L+1n)
        return {stage:"period",transient,...cycle(w,L+1n,4,base,budget)};
      if(seen.has(x))throw Error("periodic state outside proved envelope");
      seen.add(x);const pcheck=finite(w,x,0,base);
      if(!pcheck.safe)return {stage:"transient",transient,...pcheck};
      const b=summary(w,x);base+=outMass(b,x,0);x=endState(b,0);transient++;
    }
    return {stage:"period",transient,...cycle(w,L,Number(x-L),base,budget)};
  }
  return {summary,endState,outMass,carryAt,seekMass,lowerFixed,finite,cycle,frozen,stats:()=>({builds})};
}
function runTests(makeRankOracle){
  const A=add=>({type:0,add:BigInt(add)}),C=k=>({type:1,k:BigInt(k)}),J=(a,b)=>({type:2,a,b});
  function word(a){if(!a.length)return A(0);if(a.length===1)return a[0];let m=a.length>>1;return J(word(a.slice(0,m)),word(a.slice(m)))}
  function direct(w,x){
    let mass=0n,input=0n,cs=[];
    for(const a of w){
      if(a.type===0){x+=a.add;continue}
      let z=x+a.k,y=z%2n===0n?z/2n+2n:(z+9n)/2n;
      mass+=x+a.k+6n-y;
      if(z%2n===0n)cs.push({inputRank:input,mass,post:y});
      input++;x=y;
    }
    return {x,mass,cs};
  }
  const eq=(a,b)=>a===null?b===null:b!==null&&a.inputRank===b.inputRank&&a.mass===b.mass&&a.post===b.post;
  let seed=54378521;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  let summaryChecks=0,rankChecks=0,seekChecks=0,periodChecks=0,frozenChecks=0,positive=0,negative=0;
  for(let trial=0;trial<1200;trial++){
    let w=Array.from({length:1+rnd(25)},()=>rnd(4)===0?A(rnd(30)):C(rnd(34)-2)),v=word(w),L=BigInt(2+rnd(100)),o=makeRankOracle(),s=o.summary(v,L);
    for(let r=0;r<5;r++){
      let d=direct(w,L+BigInt(r));summaryChecks++;
      if(o.endState(s,r)!==d.x||o.outMass(s,L,r)!==d.mass||s.count[r]!==BigInt(d.cs.length))throw Error("summary mismatch");
      for(let i=0;i<d.cs.length;i++){rankChecks++;if(!eq(o.carryAt(v,L,r,BigInt(i)),d.cs[i]))throw Error("rank mismatch")}
      const targets=new Set(d.cs.map(q=>q.mass));for(let i=0;i<10;i++)targets.add(BigInt(rnd(Number(d.mass)+2)));
      for(const m of targets){seekChecks++;if(!eq(o.seekMass(v,L,r,m),d.cs.find(q=>q.mass===m)??null))throw Error("seek mismatch")}
    }
  }
  // Independent direct eventual orbit and power enumeration. At most
  // 4*5^(b-1) consecutive large exponents suffice for these test moduli.
  function brute(w,x,base,S,prefix=[]){
    let p=direct(prefix,x),all=p.cs.map(c=>base+c.mass);
    base+=p.mass;x=p.x;
    const seen=new Map(),parts=[];
    let B=base;
    for(;;){
      if(seen.has(x)){
        const j=seen.get(x);
        const early=parts.slice(0,j).flatMap(a=>a.cs.map(c=>a.base+c.mass));
        const periodic=parts.slice(j).flatMap(a=>a.cs.map(c=>a.base+c.mass));
        const shift=BigInt(parts.length-j)*S;
        let mx=periodic.reduce((a,b)=>a>b?a:b,1n),period=1n,t=shift;
        while(t%2n===0n)t/=2n;
        if(t>1n)period=4n*t/5n;
        const maxExp=BigInt(mx.toString(2).length+shift.toString(2).length)+period+2n;
        for(let e=0n;e<=maxExp;e++){
          const q=1n<<e;
          if(all.includes(q)||early.includes(q)||periodic.some(y=>q>=y&&(q-y)%shift===0n))return true;
        }
        return false;
      }
      seen.set(x,parts.length);let q=direct(w,x);parts.push({...q,base:B});B+=q.mass;x=q.x;
      if(parts.length>200)throw Error("brute cycle limit");
    }
  }
  for(let trial=0;trial<800;trial++){
    let S=2n**BigInt(3+rnd(5))*5n**BigInt(rnd(3)),remain=S,w=[];
    let n=1+rnd(8);for(let i=0;i<n&&remain>=4n;i++){let mass=4n+BigInt(rnd(Number(remain-3n)));w.push(C(mass-6n));remain-=mass}
    if(remain>0n)w.push(A(remain));let v=word(w),o=makeRankOracle(),L=o.lowerFixed(v),base=BigInt(rnd(Number(S)*2+1))-1n;
    for(let r=0;r<5;r++){let q=o.cycle(v,L,r,base,10000),want=brute(w,L+BigInt(r),base,S);periodChecks++;
      if((q.status==="possible")!==want||q.status==="budget")throw Error("cycle classification mismatch");
      if(want)positive++;else negative++;
    }
    const p=[A(rnd(17)),C(rnd(15)-2),A(rnd(9))],x=BigInt(2+rnd(250)),z0=x+base+2n;
    let q=o.frozen(word(p),v,x,z0,10000),want=brute(w,x,base,S,p),possible=q.status==="possible"||q.safe===false;frozenChecks++;
    if(possible!==want||q.status==="budget")throw Error("frozen classification mismatch");
  }
  const o=makeRankOracle();let v=C(2);
  for(let i=0;i<4096;i++)v=J(v,v);
  const N=1n<<4096n,S=8n*N,s=o.summary(v,6n),q=o.cycle(v,6n,3,S+1n,100);
  if(s.count[3]!==N/2n||q.status!=="safe")throw Error("huge period mismatch");
  let last=o.carryAt(v,6n,3,N/2n-1n);
  if(last.inputRank!==N-2n||last.mass!==S-6n||!eq(o.seekMass(v,6n,3,S-6n),last)||o.seekMass(v,6n,3,S-1n)!==null)throw Error("huge rank seek mismatch");
  return {summaryChecks,rankChecks,seekChecks,periodChecks,frozenChecks,positive,negative,huge:{logicalCarries:"2^4096",outputCarries:"2^4095",summaryBuilds:o.stats().builds,periodStatus:q.status,queries:String(q.queries),lastInputRank:"2^4096-2",lastOutputMass:"8*2^4096-6"}};
}
module.exports={makeRankOracle};
if(require.main===module) console.log(JSON.stringify(runTests(makeRankOracle),null,2));
