function makeDualIndex(K){
  let seed=0xF421DD,visits=0;
  const max=(a,b)=>a>b?a:b,sum=x=>x?x.sum:0n,def=x=>x?x.def:0n;
  const priority=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
  function pull(x){
    if(!x)return x;
    let W=x.V-x.S,k=x.hi-x.lo+1n,l=sum(x.a),mid=k*W;
    if(x.V>2n*x.S)throw Error("threshold exceeds positional cap");
    x.sum=l+mid+sum(x.b);
    x.def=def(x.a)+k*(2n*x.S-x.V)+def(x.b);
    x.mx=l+(W>0n?mid:W);
    if(x.a)x.mx=max(x.mx,x.a.mx);
    if(x.b)x.mx=max(x.mx,l+mid+x.b.mx);
    return x;
  }
  function node(lo,hi,V,S){return pull({lo,hi,V,S,p:priority(),a:null,b:null,lazy:1n})}
  function scale(x,f){if(x){x.V*=f;x.S*=f;x.sum*=f;x.def*=f;x.mx*=f;x.lazy*=f}return x}
  function push(x){if(x&&x.lazy!==1n){scale(x.a,x.lazy);scale(x.b,x.lazy);x.lazy=1n}}
  function join(a,b){if(!a||!b)return a||b;visits++;if(a.p<b.p){push(a);a.b=join(a.b,b);return pull(a)}push(b);b.a=join(a,b.a);return pull(b)}
  function split(x,t){
    if(!x)return [null,null];
    visits++;push(x);
    if(t<=x.lo){let [a,b]=split(x.a,t);x.a=b;return [a,pull(x)]}
    if(t>x.hi){let [a,b]=split(x.b,t);x.b=a;return [pull(x),b]}
    return [join(x.a,node(x.lo,t-1n,x.V,x.S)),join(node(t,x.hi,x.V,x.S),x.b)];
  }
  function seek(x,budget){
    if(!x||x.mx<=budget)throw Error("no deadline");
    visits++;push(x);
    if(x.a&&x.a.mx>budget)return seek(x.a,budget);
    budget-=sum(x.a);
    const W=x.V-x.S,k=x.hi-x.lo+1n;
    if(W>0n&&k*W>budget){const j=budget/W+1n;return {t:x.lo+j-1n,q:budget+1n-(j-1n)*W,V:x.V,S:x.S}}
    return seek(x.b,budget-k*W);
  }
  let root=K>0n?node(1n,K,2n,1n):null,cap=K,failure=null;
  function point(t){let x=root;while(x){visits++;push(x);if(t<x.lo)x=x.a;else if(t>x.hi)x=x.b;else return {V:x.V,S:x.S}}throw Error("point outside safe cap")}
  function insert(b,q,id,protect=false){
    if(q<1n)throw Error("nonpositive Q");
    if(b>=cap)return {alive:true,q,charge:0n};
    const [past,future]=split(root,b+1n);
    if(future.mx<=q-1n){let out={alive:true,q:q-future.sum,charge:future.def};root=join(past,scale(future,2n));return out}
    const d=seek(future,q-1n),[live,fromDeath]=split(future,d.t);
    if(protect||q%2n===0n){root=join(past,scale(live,2n));cap=d.t-1n;failure={...d,id,kind:protect?"protected-farthest":d.q+d.S===d.V?"even-short":"even-terminal"};return {alive:false,failure}}
    if(d.q<1n||d.q%2n!==1n||d.q+d.S>=d.V)throw Error("bad odd deletion");
    const [at,after]=split(fromDeath,d.t+1n);
    if(!at||at.lo!==d.t||at.hi!==d.t||at.a||at.b)throw Error("bad point split");
    push(at);at.V+=d.q+d.S+1n;at.S*=2n;pull(at);
    root=join(join(past,scale(live,2n)),join(at,after));
    return {alive:false,t:d.t,q:d.q};
  }
  return {point,insert,get cap(){return cap},get failure(){return failure},get visits(){return visits}};
}

function runDualIndex(near,b,K,full=true){
  if(!near.length)throw Error("nonempty list");
  if(b%2n||b<(2n<<BigInt(near.length)))throw Error("leader bound");
  let C=0n;const ix=makeDualIndex(K),rows=near.map(({p,q},id)=>{let r={q,id,b:0n,C,protect:id===0};if(p<(2n<<BigInt(id))+1n||q<1n)throw Error("initial strict-P/positive-Q budget");C+=p;return r});
  for(const r of rows)r.result=ix.insert(0n,r.q,r.id,r.protect);
  if(full)for(let t=1n;t<=ix.cap;t++){
    const {S,V}=ix.point(t),q=b+S-1n-V,r={q,id:rows.length,b:t,C:C-2n*S+V};
    if(q<1n||q%2n!==1n)throw Error("birth parity");
    C+=2n*V-1n;b=2n*V;r.result=ix.insert(t,q,r.id);rows.push(r);
  }
  if(ix.failure||!full)return {ix,rows,near:null};
  const alive=rows.filter(r=>r.result.alive).map(r=>({C:r.C-r.result.charge,q:r.result.q}));
  if(alive[0].C!==0n)throw Error("initial boundary");
  const out=alive.map((r,i)=>({p:(i+1<alive.length?alive[i+1].C:C)-r.C,q:r.q,mark:true}));
  if(out.some((r,i)=>r.p<(2n<<BigInt(i))+1n||r.q<1n)||b<(2n<<BigInt(out.length)))throw Error("endpoint invariant");
  return {ix,rows,near:out,b,totalP:C};
}

function dualStep(near,b){
  let V=2n,S=1n,C=0n,alive=[],deaths=[];
  for(let i=0;i<near.length;i++){
    const {p,q}=near[i];if(p<2n*S+1n||q<1n)throw Error("input invariant");
    const J=q+S;
    if(J<=V){
      if(i===0||q%2n===0n)return {failure:i,kind:i===0?"protected-farthest":J===V?"even-short":"even-terminal"};
      deaths.push(i);V+=J+1n;
    }else{alive.push({C:C-2n*S+V,q:J-V});V*=2n}
    S*=2n;C+=p;
  }
  alive.push({C:C-2n*S+V,q:b+S-1n-V});
  C+=2n*V-1n;b=2n*V;
  return {near:alive.map((r,i)=>({p:(i+1<alive.length?alive[i+1].C:C)-r.C,q:r.q,mark:true})),b,deaths};
}

function budget(near,b,K){
  let n=near.length;
  return n>0&&b%2n===0n&&b>=(2n<<BigInt(n))&&near.every(({p,q},i)=>{const s=1n<<BigInt(i);return p>=2n*s+1n&&q>=1n&&(i>0&&q%2n===1n||q>=K*s+1n)});
}

function selftest(){
  let seed=0xD421;const rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
  const eq=(x,y)=>x.length===y.length&&x.every((r,i)=>r.p===y[i].p&&r.q===y[i].q);
  let cases=0,safe=0,fail=0,rows=0,deaths=0,visits=0;
  for(let c=0;c<1800;c++){
    const n=1+rng(15),K=BigInt(1+rng(100)),b=2n*(1n<<BigInt(n))+2n*BigInt(rng(1000));
    const near=Array.from({length:n},(_,i)=>{const S=1n<<BigInt(i);return {p:2n*S+BigInt(1+rng(100)),q:i===0?(c%3?K+BigInt(1+rng(100)):BigInt(1+rng(100))):BigInt(1+rng(150))*S+BigInt(rng(11)),mark:true}});
    let x=near,y=b,t=1n,d=0;
    for(;t<=K;t++){const z=dualStep(x,y);if(z.failure!==undefined)break;x=z.near;y=z.b;d+=z.deaths.length}
    const ix=runDualIndex(near,b,K),guard=runDualIndex(near,b,K,false);
    if((ix.ix.failure?.t??null)!==(t<=K?t:null)||(guard.ix.failure?.t??null)!==(t<=K?t:null))throw Error("deadline mismatch "+c);
    if(t>K){if(!eq(x,ix.near)||y!==ix.b)throw Error("paired endpoint mismatch "+c);safe++;rows+=x.length;deaths+=d}else fail++;
    if(budget(near,b,K)&&t<=K)throw Error("invalid sufficient parity budget");
    visits+=ix.ix.visits;cases++;
  }
  const H=1n<<8214n,huge=runDualIndex([{p:3n,q:H+1n},{p:5n,q:3n},{p:9n,q:4n*H+2n}],16n,H,false);
  return {cases,safe,fail,rows,deaths,visits,hugeBits:H.toString(2).length,hugeVisits:huge.ix.visits,hugeSafe:huge.ix.cap===H};
}

if(typeof module!=='undefined')module.exports={makeDualIndex,runDualIndex,dualStep,budget,selftest};
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(selftest()));
