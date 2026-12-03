// Trace-guided DFA inference for FAR. The trace is used only to propose a
// finite DFA; exact pushdown saturation, independent Python masks, and Lean
// decide +kernel are the acceptance conditions. Never certify from sampling.
const fs=require("fs");
function sample(code,steps,rev,labMode=0){
  const a=code.match(/.../g),s=new Set(),T=[[-1,-1,0n]];
  T[0][0]=0; let h=0,q=0,lo=0,hi=0;
  function add(bits,label){let i=0;for(let b of bits){let j=T[i][b];if(j<0){j=T.length;T[i][b]=j;T.push([-1,-1,0n])}i=j;}T[i][2]|=1n<<BigInt(label)}
  for(let n=0;n<steps;n++){
    let b=+s.has(h),a1=a[2*q+b];if(a1==="---")return {halt:n};
    let bits=[],side=rev===0?-1:1,far=side===-1?lo:hi;
    for(let i=far;i!==h;i-=side){if(side===-1&&i>h||side===1&&i<h)break;bits.push(+s.has(i))}
    let label=2*q+b;
    if(labMode){let v=0;for(let j=1;j<=labMode;j++)v=2*v+ +s.has(h-side*j);label=label*(1<<labMode)+v;}
    add(bits,label);
    if(a1[0]==="1")s.add(h);else s.delete(h);
    h+=a1[1]==="R"?1:-1;lo=Math.min(lo,h);hi=Math.max(hi,h);q=a1.charCodeAt(2)-65;
    if(T.length>100000||hi-lo>10000)return {tooLarge:true};
  }
  return {T};
}
// Blue-fringe deterministic folding with transactional union-find. Label sets
// are merely search heuristics, not semantic constraints. Missing transitions
// can be completed to the initial state or a fresh sink.
function learn(T,mode,seed=0,fill=0,maxStates=128){
  const N=T.length,par=Array.from({length:N},(_,i)=>i),lab=T.map(t=>t[2]),d=T.map(t=>t.slice(0,2));
  function root(i){while(par[i]!==i)i=par[i];return i}
  function trymerge(x,y){
    let hist=[],queue=[[x,y]];
    for(let j=0;j<queue.length;j++){
      let [a,b]=queue[j];a=root(a);b=root(b);if(a===b)continue;let u=lab[a],v=lab[b];
      if(u&&v&&(mode===0?u!==v:mode===1?!(u&v):mode===2?((u&v)!==u&&(u&v)!==v):false)){
        for(let i=hist.length-1;i>=0;i--){let [a,b,l,e]=hist[i];par[b]=b;lab[a]=l;d[a]=e;}return false;
      }
      hist.push([a,b,u,d[a].slice()]);par[b]=a;lab[a]|=v;
      for(let c=0;c<2;c++){let x=d[a][c],y=d[b][c];if(x<0)d[a][c]=y;else if(y>=0)queue.push([x,y])}
    }
    return true;
  }
  let red=[0],i=0;
  while(true){
    red=[...new Set(red.map(root))];let rs=new Set(red),blue=[];
    for(let a of red)for(let b of d[a])if(b>=0&&!rs.has(root(b)))blue.push(root(b));
    if(!blue.length)break;blue=[...new Set(blue)];
    let b=blue[(seed+i*17)%blue.length];i++;
    let order=red.slice();
    if(seed%3===1)order.reverse();
    else if(seed%3===2)order.sort((x,y)=>Number(Boolean(lab[y]&lab[b]))-Number(Boolean(lab[x]&lab[b])));
    let ok=false;for(let a of order)if(trymerge(a,b)){ok=true;break}
    if(!ok)red.push(b);if(red.length>maxStates)return null;
  }
  let ids=new Map([[root(0),0]]),states=[root(0)],D=[];
  for(let j=0;j<states.length;j++)for(let b of d[states[j]]){
    if(b<0){D.push(fill?-1:0);continue;}
    let k=root(b),id=ids.get(k);if(id===undefined){id=states.length;states.push(k);ids.set(k,id)}D.push(id);
  }
  if(fill&&D.includes(-1)){let n=D.length/2;D=D.map(x=>x<0?n:x);D.push(n,n)}
  if(D[0]!==0)throw Error("blank loop");
  return D;
}
// Exact saturation over one DFA stack and the other unbounded stack.
// A positive result is a fixed point with initial state not in the zero
// backward closure of the hole. Python independently reconstructs all masks.
function far(code,rev,D){
  let p=code.match(/.../g),d=D.length/2,N=6*d+1,bit=Array.from({length:N},(_,i)=>1n<<BigInt(i)),h=bit[N-1],T=Array(2*N).fill(0n),rules=[],incoming=Array.from({length:d},()=>[]);
  for(let i=0;i<2*d;i++)incoming[D[i]].push(i);T[N-1]=T[2*N-1]=h;
  for(let b=0;b<2;b++)for(let l=0;l<d;l++)for(let q=0;q<6;q++){
    let a=p[2*q+b],dst=b*N+6*l+q;
    if(a==="---"){T[dst]=h;continue;}
    let n=a.charCodeAt(2)-65,w=+a[0],r=+(a[1]==="R");
    if(r!==rev)T[dst]=bit[6*D[2*l+w]+n];
    else for(let j of incoming[l])rules.push([dst,(j%2)*N+6*(j>>1)+n,w*N]);
  }
  let idx=new Map(bit.map((v,i)=>[v,i]));
  for(let round=0;round<1000;round++){
    let change=false;
    for(let [dst,src,off] of rules){
      let v=T[src],x=T[dst];while(v){let t=v&-v;v-=t;x|=T[off+idx.get(t)]}
      if(x!==T[dst]){T[dst]=x;change=true}
    }
    let zero=h;
    while(true){let old=zero;for(let i=0;i<N;i++)if(T[i]&zero)zero|=bit[i];if(zero&1n)return null;if(old===zero)break}
    if(!change)return {round,d};
  }
  return null;
}
function solve(t,seconds=90){
  const start=Date.now(),seen=[new Set(),new Set()];let tries=0;
  for(let steps of [500,2000,10000,50000])for(let rev of [0,1])for(let labMode of [0,1,2,3]){
    if(Date.now()-start>seconds*1000)return {tries,timeout:true};
    let s=sample(t,steps,rev,labMode);if(s.halt!==undefined)return {tries,halt:s.halt};if(!s.T)continue;
    for(let mode of [2,0,1,3])for(let seed of [0,1,2,3,4,5,7,11])for(let fill of [1,0]){
      if(Date.now()-start>seconds*1000)return {tries,timeout:true};
      let D=learn(s.T,mode,seed,fill);if(!D||D.length>256)continue;
      let key=D.join(",");if(seen[rev].has(key))continue;seen[rev].add(key);tries++;
      let r=far(t,rev,D);if(r)return {tries,hit:{table:t,dfa:D,reverse:rev,size:D.length/2,steps,labMode,mode,seed,fill,round:r.round}};
    }
  }
  return {tries};
}
if(require.main===module){
  const misses=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),hits={};
  for(let [i,t] of Object.entries(misses)){
    let r=solve(t,Number(process.argv[4]||90));
    if(r.hit){hits[i]=r.hit;console.log("LEARN_HIT",i,JSON.stringify(r.hit))}
    else console.log("LEARN_MISS",i,t,JSON.stringify(r));
    fs.writeFileSync(process.argv[3],JSON.stringify(hits,null,2)+"\n");
  }
  fs.writeFileSync(process.argv[3],JSON.stringify(hits,null,2)+"\n");
}
module.exports={sample,learn,far,solve};
