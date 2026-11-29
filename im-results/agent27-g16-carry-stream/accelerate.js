// Exact event-stream accelerator for the G16 common orbit.
// Derived from Yeyito777/bbchallenge-discoveries @ 8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b,
// bb6-reductions/g16/rocq/theories/Spec.v. No floating point arithmetic.
// A quiet node stores duration and aggregate additions, and is only cut at carry boundaries.
function G16({nodeLimit=1000000,evalLimit=2000000,maxCycles=10000}={}) {
  let nodes=0, evals=0, localNodes=0, localEvals=0, maxLocalNodes=0;
  let leaves=new Map(), pairs=new Map();
  function alloc(z){if(++localNodes>nodeLimit)throw Error("node limit");maxLocalNodes=Math.max(maxLocalNodes,localNodes);return {id:++nodes,...z}}
  function quiet(n,a=0n){let k="Q"+n+","+a; if(leaves.has(k))return leaves.get(k);let z=alloc({k:"Q",n,c:0n,a});leaves.set(k,z);return z}
  function carry(v){let key="C"+v;if(leaves.has(key))return leaves.get(key);let z=alloc({k:"C",v,n:1n,c:1n,a:0n});leaves.set(key,z);return z}
  const Z=quiet(0n);
  function cat(l,r){if(l.n===0n)return r;if(r.n===0n)return l;if(!l.c&&!r.c)return quiet(l.n+r.n,l.a+r.a);let key=l.id+","+r.id;if(pairs.has(key))return pairs.get(key);let z=alloc({k:"B",l,r,n:l.n+r.n,c:l.c+r.c,a:l.a+r.a});pairs.set(key,z);return z}
  function join(ar,l=0,r=ar.length){if(l===r)return Z;if(r===l+1)return ar[l];let m=(l+r)>>1;return cat(join(ar,l,m),join(ar,m,r))}
  function drop(w,i){if(i===0n)return w;if(i>=w.n)return Z;if(w.k!=="B")throw Error("cut not after carry");return i<w.l.n?cat(drop(w.l,i),w.r):drop(w.r,i-w.l.n)}
  function suffix(s,t){let d=t-s.t;if(d<0n)throw Error("negative start");if(d<s.p.n)return {p:drop(s.p,d),q:s.q};d=(d-s.p.n)%s.q.n;return {p:d?drop(s.q,d):Z,q:s.q}}
  function make(s,t,x) {
    // Reclaim all construction caches from the preceding level; only s survives.
    leaves=new Map();pairs=new Map();localNodes=0;localEvals=0;
    const {p,q}=suffix(s,t),memo=new Map();
    function ev(w,x){if(!w.c)return [x+w.a,quiet(w.n)];let k=w.id+","+x;if(memo.has(k))return memo.get(k);evals++;if(++localEvals>evalLimit)throw Error("evaluation limit");let out;
      if(w.k==="C"){let r=x+w.v;if(r<0n)r=0n;out=r%2n?[(r+9n)/2n,quiet(1n,(r+3n)/2n)]:[r/2n+2n,carry(r/2n-2n)]}
      else {let [y,l]=ev(w.l,x),[z,r]=ev(w.r,y);out=[z,cat(l,r)]}
      memo.set(k,out);return out
    }
    let [y,pout]=ev(p,x);
    if(!q.c)return {t,p:pout,q:quiet(1n),cycles:0,memo:memo.size};
    let seen=new Map(),a=[];
    while(!seen.has(y.toString())){if(a.length>=maxCycles)throw Error("cycle limit");seen.set(y.toString(),a.length);let r=ev(q,y);y=r[0];a.push(r[1])}
    let i=seen.get(y.toString());return {t,p:cat(pout,join(a,0,i)),q:join(a,i),cycles:a.length,memo:memo.size}
  }
  function first(w){if(!w.c)throw Error("no carry");if(w.k==="C")return {i:0n,a:0n,k:w.v};if(w.l.c)return first(w.l);let z=first(w.r);return {i:w.l.n+z.i,a:w.l.a+z.a,k:z.k}}
  function event(s,t,x){let {p,q}=suffix(s,t);if(p.c){let f=first(p);return {t:t+f.i+1n,Q:x+f.a+f.k+4n}}if(!q.c)return null;let f=first(q);return {t:t+p.n+f.i+1n,Q:x+p.a+f.a+f.k+4n}}
  let base={t:0n,p:Z,q:carry(2n)},stream=make(base,0n,9n),t=0n,x=10n,m=2;
  function run(n,emit=()=>{}){let out=[];for(let j=0;j<n;j++){
    let e=event(stream,t,x);if(!e){const row={trap:true,t,m};out.push(row);emit(row);break}
    const Q=e.Q;if(Q<2n)throw Error("top Q<2");let odd=Q,v=0,entries=[];while(odd%2n===0n){odd/=2n;v++;entries.push(odd)}
    const hit=odd===1n;let row={t:e.t,P:Q-2n,m,v,odd,hit,period:stream.q.n,periodCarries:stream.q.c,nodes,evals,maxLocalNodes};out.push(row);emit(row);
    if(hit||j+1===n)break;
    entries.push((odd+5n)/2n,(odd-1n)/2n);t=e.t;
    for(let i=0;i<entries.length-1;i++)stream=make(stream,t,entries[i]);
    x=entries[entries.length-1];m+=entries.length-1;
  }return out}
  return {run,stats:()=>({nodes,evals,maxLocalNodes})}
}
if(require.main===module){
 const count=Number(process.argv[2]||15);
 const nodeLimit=Number(process.env.G16_NODE_LIMIT||1000000);
 const evalLimit=Number(process.env.G16_EVAL_LIMIT||2000000);
 const stringify=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
 G16({nodeLimit,evalLimit}).run(count,row=>console.log(stringify(row)));
}
module.exports={G16};
