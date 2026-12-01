// Exact birth-order weighted deadline index for F421 flexible secondary P-only cycles.
// A fixed prefix certificate never iterates over the time horizon.
function makeIndex(T,H0=2n){
  if(typeof T!=="bigint"||T<0n||H0<2n||H0%2n)throw Error("bad horizon or threshold");
  let seed=0x421D1EAD,visits=0,intervals=0;
  function rng(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
  const weight=x=>x?x.sum:0n,mask=x=>x?x.mask:0;
  function node(lo,hi,H,count){
    if(hi<=lo)throw Error("empty interval");intervals++;
    return {lo,hi,H,count,priority:rng(),left:null,right:null,mul:1n,add:0n,len:hi-lo,sum:(hi-lo)*H,mask:1<<Number(H%4n)};
  }
  function pull(x){
    x.len=x.hi-x.lo+(x.left?x.left.len:0n)+(x.right?x.right.len:0n);
    x.sum=(x.hi-x.lo)*x.H+weight(x.left)+weight(x.right);
    x.mask=(1<<Number(x.H%4n))|mask(x.left)|mask(x.right);return x;
  }
  function apply(x,m,a){
    if(!x)return;x.H*=m;x.sum*=m;x.mul*=m;x.count+=a;x.add+=a;
    if(m!==1n){let next=0;for(let i=0;i<4;i++)if(x.mask&(1<<i))next|=1<<Number((BigInt(i)*m)%4n);x.mask=next;}
  }
  function push(x){if(x&&(x.mul!==1n||x.add!==0n)){apply(x.left,x.mul,x.add);apply(x.right,x.mul,x.add);x.mul=1n;x.add=0n;}}
  function merge(a,b){
    if(!a)return b;if(!b)return a;visits++;
    if(a.priority<=b.priority){push(a);a.right=merge(a.right,b);return pull(a);}
    push(b);b.left=merge(a,b.left);return pull(b);
  }
  function split(x,t){
    if(!x)return [null,null];visits++;push(x);
    if(t<=x.lo){let [a,b]=split(x.left,t);x.left=b;return [a,pull(x)];}
    if(t>=x.hi){let [a,b]=split(x.right,t);x.right=a;return [pull(x),b];}
    return [merge(x.left,node(x.lo,t,x.H,x.count)),merge(node(t,x.hi,x.H,x.count),x.right)];
  }
  let root=T?node(1n,T+1n,H0,0n):null;
  function range(lo,hi,fn){
    if(lo<1n||hi>T+1n||hi<lo)throw Error("bad interval");
    if(lo===hi)return fn(null);
    const [a,bc]=split(root,lo),[b,c]=split(bc,hi);
    const ans=fn(b);root=merge(merge(a,b),c);return ans;
  }
  function mulAlive(lo,hi){range(lo,hi,x=>apply(x,2n,1n));}
  function deathAt(t,p){range(t,t+1n,x=>{
    if(!x||x.left||x.right||x.len!==1n)throw Error("point not isolated");
    push(x);x.H+=p;x.count++;pull(x);
  });}
  function point(t){
    if(t<1n||t>T)throw Error("bad point");
    let x=root;while(x){visits++;push(x);
      if(t<x.lo)x=x.left;else if(t>=x.hi)x=x.right;else return {H:x.H,count:x.count};
    }throw Error("missing interval");
  }
  function seek(x,target){
    if(!x||target<=0n||target>x.sum)throw Error("seek out of range");
    let paid=0n;
    for(;;){visits++;push(x);const L=weight(x.left);
      if(target<=L){x=x.left;continue;}target-=L;paid+=L;
      const W=(x.hi-x.lo)*x.H;
      if(target<=W){const j=(target-1n)/x.H;return {t:x.lo+j,H:x.H,paid:paid+j*x.H};}
      target-=W;paid+=W;x=x.right;
    }
  }
  function deadline(b,P,cap){
    if(P<3n||b<0n||cap>T||cap<b)throw Error("invalid row");
    return range(b+1n,cap+1n,x=>{
      if(!x||x.sum<P-2n)return {kind:"alive",end:P-weight(x)};
      const {t,H,paid}=seek(x,P-2n),p=P-paid;
      if(p<=H)return p%2n?{kind:"odd-terminal",t,p,H}:{kind:"death",t,p,H};
      const r=p-H;if(r<1n||r>2n)throw Error("bad first crossing");
      return {kind:"short-survivor",t,p,H};
    });
  }
  let cap=T,failure=null,records=[];
  function addRow(id,b,P){
    if(b>cap)throw Error("birth past safe cap");
    const q=deadline(b,P,cap),row={id,b,P,...q};
    if(q.kind==="alive")mulAlive(b+1n,cap+1n);
    else if(q.kind==="death"){mulAlive(b+1n,q.t);deathAt(q.t,q.p);}
    else{cap=q.t-1n;failure={id,...q};mulAlive(b+1n,q.t);}
    records.push(row);return row;
  }
  function initial(Ps){for(let i=0;i<Ps.length;i++)addRow(BigInt(i),0n,Ps[i]);}
  function births(startId,maxBirths=null){
    if(maxBirths!==null&&maxBirths<0n)throw Error("birth limit");
    let b=1n;
    for(;b<=cap&&(maxBirths===null||b<=maxBirths);b++){
      const {H,count}=point(b);addRow(BigInt(startId)+b-1n,b,(H0<<count)+H);
    }
    return {births:b-1n,complete:b>cap};
  }
  function result(){
    const boundaryDiv4=range(1n,cap+1n,x=>!(mask(x)&~1));
    return {safeThrough:cap,failure,boundaryDiv4,records,visits,intervals};
  }
  return {initial,births,addRow,point,result};
}
function scanPrefix(Ps,T,H0=8n){
  const A=makeIndex(T,H0);A.initial(Ps);return A.result();
}
function runFull(Ps,T,H0=2n,maxBirths=null){
  const A=makeIndex(T,H0);A.initial(Ps);const b=A.births(Ps.length,maxBirths);
  return {...A.result(),...b};
}
// If every untracked initial row is a positive multiple of four and the
// boundary threshold remains divisible by four, all untracked initial rows
// and future births are safe up to safeThrough, with no simulation of them.
function certifyDiv4Tail(prefix,T,H0=8n){
  if(H0%4n)throw Error("birth base must be divisible by 4");
  const a=scanPrefix(prefix,T,H0);return {...a,tailCertified:a.boundaryDiv4};
}
function direct(Ps,T,H0=2n,makeBirths=true){
  let rows=Ps.map((p,id)=>({p,id:BigInt(id)}));
  for(let t=1n;t<=T;t++){
    let H=H0,out=[];
    for(const {p,id} of rows){
      if(p<=H){
        if(p%2n)return {failure:{id,kind:"odd-terminal",t,p,H}};H+=p;
      }else{
        if(p-H<3n)return {failure:{id,kind:"short-survivor",t,p,H}};
        out.push({id,p:p-H});H*=2n;
      }
    }
    if(makeBirths)out.push({id:BigInt(Ps.length)+t-1n,p:(H0<<BigInt(rows.length))+H});
    rows=out;
  }
  return {failure:null,rows};
}
function verify(){
  let seed=0xC0FFEE;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
  function sameFailure(a,b){return a===null&&b===null||a!==null&&b!==null&&["id","kind","t","p","H"].every(k=>a[k]===b[k]);}
  let full=0,prefix=0,tail=0,failures=0,safe=0,visits=0;
  for(let j=0;j<1800;j++){
    const H0=2n<<BigInt(rnd(4)),T=BigInt(rnd(40)),m=1+rnd(12);
    const Ps=Array.from({length:m},(_,i)=>j%3===0?(H0<<BigInt(i))*BigInt(2+rnd(20)):3n+BigInt(rnd(3000)));
    const a=runFull(Ps,T,H0),b=direct(Ps,T,H0);
    if(!a.complete||!sameFailure(a.failure,b.failure))throw Error("full failure mismatch "+j);
    if(!b.failure){
      const live=a.records.filter(x=>x.kind==="alive");
      if(live.length!==b.rows.length||live.some((x,i)=>x.id!==b.rows[i].id||x.end!==b.rows[i].p))throw Error("full endpoint mismatch "+j);
      safe++;
    }else failures++;
    full++;visits+=a.visits;
    const c=scanPrefix(Ps,T,H0),d=direct(Ps,T,H0,false);
    if(!sameFailure(c.failure,d.failure))throw Error("prefix failure mismatch "+j);
    if(!d.failure){
      const live=c.records.filter(x=>x.kind==="alive");
      if(live.length!==d.rows.length||live.some((x,i)=>x.id!==d.rows[i].id||x.end!==d.rows[i].p))throw Error("prefix endpoint mismatch "+j);
    }
    prefix++;
    if(H0%4n===0n&&c.boundaryDiv4){
      const extra=Array.from({length:rnd(8)},()=>4n*BigInt(1+rnd(1000)));
      const e=direct(Ps.concat(extra),T,H0);
      if(!sameFailure(c.failure,e.failure))throw Error("div4 tail certificate mismatch "+j);
      tail++;
    }
  }
  // An astronomical synthetic time, not the authentic tertiary endpoint.
  const Q=(1n<<8215n)-123n,T=Q+100n,H0=8n;
  const a=certifyDiv4Tail([H0*Q+1n,4n*H0*(T+1n)],T,H0);
  if(!a.tailCertified||a.failure?.t!==Q||a.failure.kind!=="short-survivor"||a.failure.p!==9n||a.failure.H!==8n)throw Error("huge exact failure");
  const b=certifyDiv4Tail([4n*H0*(T+1n)],T,H0);
  if(!b.tailCertified||b.failure||b.safeThrough!==T)throw Error("huge exact safe horizon");
  return {full,prefix,tail,failures,safe,visits,hugeHorizonBits:T.toString(2).length,hugeFailureBits:Q.toString(2).length,hugeFailureVisits:a.visits,hugeSafeVisits:b.visits};
}
if(typeof module!=="undefined")module.exports={makeIndex,scanPrefix,runFull,certifyDiv4Tail,direct,verify};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify()));
