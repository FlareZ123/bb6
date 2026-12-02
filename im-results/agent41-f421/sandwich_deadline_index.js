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
    n.mx=max(left+mid+n.L,n.a?n.a.mx:0n,n.b?left+mid+n.b.mx:0n);
    return n;
  }
  function node(lo,hi,U,V,L){return pull({lo,hi,U,V,L,p:priority(),a:null,b:null,lazy:1n})}
  function scale(n,f){if(n){n.U*=f;n.V*=f;n.L*=f;n.sum*=f;n.mx*=f;n.lazy*=f}return n}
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
    return [join(n.a,node(n.lo,x-1n,n.U,n.V,n.L)),join(node(x,n.hi,n.U,n.V,n.L),n.b)];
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
  let root=K>0n?node(1n,K,2n,2n,1n):null,cap=K,failure=null;
  function point(t){
    let n=root;
    while(n){visits++;push(n);if(t<n.lo)n=n.a;else if(t>n.hi)n=n.b;else return {U:n.U,V:n.V,L:n.L}}
    throw Error("point outside safe cap");
  }
  function insert(b,P,id,protect=false){
    if(P<=0n)throw Error("nonpositive P");
    if(b>=cap)return {alive:true,p:P};
    const [past,future]=split(root,b+1n);
    if(future.mx<=P-1n){
      const p=P-future.sum;
      root=join(past,scale(future,2n));
      return {alive:true,p};
    }
    const d=seek(future,P-1n),[live,fromDeath]=split(future,d.t);
    const p=d.p;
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
    pull(at);
    root=join(join(past,scale(live,2n)),join(at,after));
    return {alive:false,t:d.t,stage:inFirst?1:2,p};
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

if(typeof module!=='undefined')module.exports={makeIndex,runIndex,brute,separateDrains,selftest};
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(selftest()));
