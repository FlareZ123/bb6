function makeIndex(K) {
  let seed=414171;
  const max=(...xs)=>xs.reduce((a,b)=>a>b?a:b);
  const sum=n=>n?n.sum:0n;
  const priority=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
  let visits=0;
  function pull(n){
    if(!n)return n;
    const W=n.U+n.V-n.L,k=n.hi-n.lo+1n,left=sum(n.a),mid=k*W;
    if(W<=0n)throw Error("nonpositive loss");
    n.sum=left+mid+sum(n.b);
    n.sumL=(n.a?n.a.sumL:0n)+k*n.L+(n.b?n.b.sumL:0n);
    n.mx=max(left+mid+n.L,n.a?n.a.mx:0n,n.b?left+mid+n.b.mx:0n);
    return n;
  }
  function node(lo,hi,U,V,L,S){return pull({lo,hi,U,V,L,S,p:priority(),a:null,b:null,lazy:1n})}
  function scale(n,f){if(n){n.U*=f;n.V*=f;n.L*=f;n.S*=f;n.sum*=f;n.sumL*=f;n.mx*=f;n.lazy*=f}return n}
  function push(n){if(n&&n.lazy!==1n){scale(n.a,n.lazy);scale(n.b,n.lazy);n.lazy=1n}}
  function join(a,b){
    if(!a||!b)return a||b;
    visits++;
    if(a.p<b.p){push(a);a.b=join(a.b,b);return pull(a)}
    push(b);b.a=join(a,b.a);return pull(b);
  }
  function split(n,x){
    if(!n)return [null,null];
    visits++;push(n);
    if(x<=n.lo){const [a,b]=split(n.a,x);n.a=b;return [a,pull(n)]}
    if(x>n.hi){const [a,b]=split(n.b,x);n.b=a;return [pull(n),b]}
    return [join(n.a,node(n.lo,x-1n,n.U,n.V,n.L,n.S)),join(node(x,n.hi,n.U,n.V,n.L,n.S),n.b)];
  }
  function seek(n,budget){
    if(!n||n.mx<=budget)throw Error("no deadline");
    visits++;push(n);
    if(n.a&&n.a.mx>budget)return seek(n.a,budget);
    budget-=sum(n.a);
    const W=n.U+n.V-n.L,k=n.hi-n.lo+1n;
    if(k*W+n.L>budget){
      const j=budget<n.L?1n:(budget-n.L)/W+1n;
      return {t:n.lo+j-1n,p:budget+1n-(j-1n)*W,U:n.U,V:n.V,L:n.L};
    }
    return seek(n.b,budget-k*W);
  }
  let root=K>0n?node(1n,K,2n,2n,1n,1n):null,cap=K,failure=null;
  function point(t){
    let n=root;
    while(n){visits++;push(n);if(t<n.lo)n=n.a;else if(t>n.hi)n=n.b;else return {U:n.U,V:n.V,L:n.L,S:n.S}}
    throw Error("point outside safe cap");
  }
  function insert(b,P,id,protect=false){
    if(P<=0n)throw Error("nonpositive P");
    if(b>=cap)return {alive:true,p:P,gain:0n};
    const [past,future]=split(root,b+1n);
    if(future.mx<=P-1n){
      const p=P-future.sum,gain=(future.sum-future.sumL)/2n;
      root=join(past,scale(future,2n));
      return {alive:true,p,gain};
    }
    const d=seek(future,P-1n),[live,fromDeath]=split(future,d.t);
    const p=d.p,gain=(live?(live.sum-live.sumL)/2n:0n);
    if(protect||P%2n===0n){
      root=join(past,scale(live,2n));cap=d.t-1n;
      failure={...d,id,kind:protect?"protected-farthest":"even-guard"};
      return {alive:false,failure};
    }
    if(p%2n!==1n||p<=0n)throw Error("unexpected odd-row deadline");
    const [at,after]=split(fromDeath,d.t+1n);
    if(!at||at.lo!==d.t||at.hi!==d.t||at.a||at.b)throw Error("point split");
    push(at);
    const inFirst=p<=d.U-1n;
    if(inFirst)at.U+=p+1n;
    else {at.U*=2n;at.V+=p-d.U+1n}
    at.S*=2n;pull(at);
    root=join(join(past,scale(live,2n)),join(at,after));
    return {alive:false,t:d.t,stage:inFirst?1:2,p,gain:gain+(p+1n)/2n};
  }
  return {point,insert,get cap(){return cap},get failure(){return failure},get visits(){return visits}};
}

function runIndex(P,K,births=true){
  if(!P.length)throw Error("nonempty list required");
  const ix=makeIndex(K),rows=P.map((p,id)=>({p,id,b:0n,protect:id===0}));
  for(let i=0;i<rows.length;i++){
    const r=rows[i];r.result=ix.insert(r.b,r.p,r.id,r.protect);
  }
  if(births)for(let b=1n;b<=ix.cap;b++){
    const {U,V,L}=ix.point(b),r={p:U+V+L-1n,id:rows.length,b,protect:false};
    if(L<2n||r.p%2n!==1n)throw Error("protected farthest birth");
    r.result=ix.insert(b,r.p,r.id);rows.push(r);
  }
  return {ix,rows};
}

function brute(P,K,full=true){
  let rows=P.map((p,id)=>({p,id})),nextId=P.length;
  const deaths=[],births=[];
  for(let t=1n;t<=K;t++){
    let U=2n,V=2n,L=1n,Y=[];
    for(const {p,id} of rows){
      if(p>=U+V+1n){Y.push({p:p-U-V+L,id});U*=2n;V*=2n;L*=2n;continue}
      if(id===0||p%2n===0n)return {failure:t,rows,deaths,births};
      if(p<=U-1n){U+=p+1n;deaths.push({id,t,stage:1,p})}
      else {V+=p-U+1n;U*=2n;deaths.push({id,t,stage:2,p})}
    }
    if(full){const p=U+V+L-1n;Y.push({p,id:nextId++});births.push(p)}
    rows=Y;
  }
  return {failure:null,rows,deaths,births};
}

function separateDrains(P){
  let T=1n,C=[],F=[];
  for(const p of P){
    if(p<=T){if(p%2n===0n)return null;T+=p+1n}
    else {if(p-T<2n)return null;C.push(p-T-1n);T=2n*T+1n}
  }
  const T1=T;T=1n;
  for(const p of C){
    if(p<=T){if(p%2n===0n)return null;T+=p+1n}
    else {if(p-T<2n)return null;F.push(p-T);T=2n*T+1n}
  }
  return [...F.map((p,j)=>p+(1n<<BigInt(j))-1n),T1+T+1n+(1n<<BigInt(F.length))];
}

function selftest(){
  let seed=321721;
  const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const eq=(x,y)=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v)===JSON.stringify(y,(_,v)=>typeof v==="bigint"?String(v):v);
  let cases=0,passed=0,failed=0,visits=0,checkedRows=0,deaths=0;
  for(let c=0;c<2400;c++){
    const K=BigInt(1+rng(96)),m=1+rng(16),full=c%2===0;
    let P=Array.from({length:m},(_,i)=>BigInt(1+rng(20000))*(1n<<BigInt(i)));
    if(c%3!==0)P[0]=3n*K+2n+BigInt(rng(100));
    for(let i=1;i<m;i++)if(rng(3)!==0)P[i]|=1n;
    const a=runIndex(P,K,full),b=brute(P,K,full);
    if((a.ix.failure?.t??null)!==b.failure)throw Error("failure cycle "+c);
    if(!b.failure){
      passed++;
      const got=a.rows.filter(r=>r.result.alive).map(r=>({p:r.result.p,id:r.id}));
      if(!eq(got,b.rows))throw Error("endpoint "+c);
      const D=a.rows.filter(r=>r.result.t).map(r=>({id:r.id,t:r.result.t,stage:r.result.stage,p:r.result.p})).sort((x,y)=>x.id-y.id);
      if(!eq(D,b.deaths.sort((x,y)=>x.id-y.id)))throw Error("deaths "+c);
      deaths+=D.length;checkedRows+=got.length;
      if(full&&!eq(a.rows.slice(m).map(r=>r.p),b.births))throw Error("birth "+c);
    }else failed++;
    visits+=a.ix.visits;cases++;
  }
  let separate=0;
  for(let c=0;c<10000;c++){
    const m=1+rng(12),P=Array.from({length:m},(_,i)=>BigInt(1+rng(80))*(1n<<BigInt(i)));
    P[0]=5n+BigInt(rng(500));
    for(let i=1;i<m;i++)if(rng(2))P[i]|=1n;
    const b=brute(P,1n),s=separateDrains(P);
    if((s===null)!==(b.failure!==null)||s&&!eq(s,b.rows.map(r=>r.p)))throw Error("separate drain "+c);
    separate++;
  }
  const H=1n<<8214n;
  let big=runIndex([3n*H+2n,7n,12n*H+8n,33n],H,false);
  return {cases,passed,failed,checkedRows,deaths,separate,visits,hugeHorizonBits:H.toString(2).length,hugeVisits:big.ix.visits,hugeSafe:big.ix.cap===H};
}

function restorePrefix(P){
  if(!P.length)throw Error("protected farthest required");
  let U=2n,L=1n,out=[];
  for(let i=0;i<P.length;i++){
    const p=P[i];
    if(p<=0n)throw Error("nonpositive initial P");
    if(p<=U-1n){
      if(i===0||p%2n===0n)return {failure:i,stage:"initial-terminal",p,U};
      U+=p+1n;continue;
    }
    const residual=p-U+1n;
    if(residual<2n)return {failure:i,stage:"initial-short",p,U};
    out.push(residual+L-1n);U*=2n;L*=2n;
  }
  return {P:out,U,L};
}

function certifyInitialPrefix(P,K){
  const r=restorePrefix(P);
  if(r.failure!==undefined)return {restore:r,firstSweep:null};
  const firstSweep=runIndex(r.P,K,false);
  const turn=firstSweep.ix.failure?null:restorePrefix(firstSweep.rows.filter(x=>x.result.alive).map(x=>x.result.p));
  return {restore:r,firstSweep,turn};
}

function runPairedIndex(near,K){
  if(!near.length)throw Error("nonempty list required");
  const ix=makeIndex(K),rows=near.map(({p,q},id)=>({p,q,id,b:0n,protect:id===0}));
  for(const r of rows)r.result=ix.insert(r.b,r.p,r.id,r.protect);
  for(let b=1n;b<=ix.cap;b++){
    const {U,V,L,S}=ix.point(b),r={p:U+V+L-1n,q:S+(U+V)/2n-1n-L,id:rows.length,b};
    if(L<2n||r.p%2n!==1n||r.q<1n)throw Error("invalid birth");
    r.result=ix.insert(b,r.p,r.id);rows.push(r);
  }
  if(ix.failure)return {ix,rows,near:null};
  let q=0n,out=[];
  for(const r of rows){
    q+=r.q+r.result.gain;
    if(r.result.alive){out.push({p:r.result.p,q,mark:true});q=0n}
  }
  if(q!==0n)throw Error("unassigned trailing ancestry");
  return {ix,rows,near:out,b:1n<<BigInt(out.length)};
}

function guardedDrain(near,a,b){
  let U=2n,g=0n,C=[];
  for(let i=0;i<near.length;i++){
    const {p,q}=near[i];
    if(p<=0n||q<1n)throw Error("invalid marked near input");
    if(p<=U-1n){
      if(p%2n===0n)throw Error("even terminal");
      g+=q+(p+1n)/2n;U+=p+1n;
    }else{
      const r=p-U+1n;if(r<2n)throw Error("short survivor");
      C.push({p:r,q:q+U/2n+g,mark:false});g=0n;U*=2n;
    }
  }
  return {C,a:a+U-2n,b:b+U/2n-1n+g};
}

function restorePaired(near,a,b){
  const d=guardedDrain(near,a,b),L=1n<<BigInt(d.C.length);
  if(!d.C.length)throw Error("farthest not protected");
  return {near:d.C.map(({p,q},i)=>{let s=1n<<BigInt(i);return {p:p+s-1n,q:q-s,mark:true}}).concat([{p:d.a+L,q:d.b-L,mark:true}]),b:2n*L};
}

function turnFromFirst(near){
  const n=near.length,d=guardedDrain(near,1n,1n<<BigInt(n)),m=d.C.length,L=1n<<BigInt(m);
  if(!m||d.C[0].q<3n||d.C.some(({q},i)=>q<(2n<<BigInt(i))+1n)||d.b<2n*L-1n)throw Error("turn budget");
  const out=d.C.map(({p,q},i)=>{let s=1n<<BigInt(i);return {p:p+2n*s-1n,q:q-2n*s,mark:true}});
  if(d.b===2n*L-1n)out.at(-1).p=d.a+2n*L+d.C.at(-1).p-1n+L;
  else out.push({p:d.a+2n*L,q:d.b-2n*L,mark:true});
  if(out.some(({p,q},i)=>p<(2n<<BigInt(i))+1n||q<1n))throw Error("turn output budget");
  return {near:out,b:4n*L};
}

if(typeof module!=='undefined')module.exports={makeIndex,runIndex,brute,separateDrains,selftest,restorePrefix,certifyInitialPrefix,runPairedIndex,guardedDrain,restorePaired,turnFromFirst};
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(selftest()));
