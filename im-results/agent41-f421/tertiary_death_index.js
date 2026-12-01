// Exact F421 birth-order deletion index and dyadic ancestry credit.
function createDeathIndex(){
  // Exact partial affine map w -> 2^d w-B, defined on w >= L.
  // C is the dyadic-scaled sum of post-step rank weights.
  const I={d:0n,B:0n,L:2n,C:0n};
  function gap(k){if(k<0n)throw Error("negative gap");return k===0n?I:{d:0n,B:3n*k,L:3n*k+2n,C:k}}
  function ceilPow2(n,d){return n<=0n?0n:((n-1n)>>d)+1n}
  function compose(x,y){
    if(x===I)return y;if(y===I)return x;
    const h=ceilPow2(y.L+x.B,x.d);
    return {d:x.d+y.d,B:(x.B<<y.d)+y.B,L:x.L>h?x.L:h,C:(x.C<<y.d)+y.C};
  }
  function params(a,b1,b2){
    let d=BigInt(a+b1+b2),F=1n<<d,g=1n<<BigInt(b1+b2),j=1n<<BigInt(b2);
    let T=a===0?(b1===0?4n:3n):(a===1&&b1===0?3n:2n);
    return {d,F,g,j,T};
  }
  function event(a,b1,b2){
    const {d,F,g,j,T}=params(a,b1,b2);
    return {d,B:2n*F+g+j-1n,L:T+1n,C:1n};
  }
  function birth(a,b1,b2){
    const {F,g,j}=params(a,b1,b2);
    return {w:1n+2n*F+g+j,v:4n*F+g+j-2n};
  }
  function kind(w,a,b1,b2){
    if(w===2n)return "A";
    if(w===3n&&a===0)return "B1";
    if(b1===0&&(w===4n&&a===0||w===3n&&a===1))return "B2";
    throw Error("not a death: "+[w,a,b1,b2]);
  }
  let root=null,seed=0xE421D34D,visits=0;
  function rng(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
  function pull(x){
    x.lo=x.left?x.left.lo:x.t;x.hi=x.right?x.right.hi:x.t;
    x.ev=event(x.a,x.b1,x.b2);let block=x.ev;
    if(x.left)block=compose(compose(x.left.block,gap(x.t-x.left.hi-1n)),block);
    if(x.right)block=compose(compose(block,gap(x.right.lo-x.t-1n)),x.right.block);
    x.block=block;
    x.count=(x.left?x.left.count:0)+(x.right?x.right.count:0)+x.a+x.b1+x.b2;
    return x;
  }
  function rotR(x){let y=x.left;x.left=y.right;y.right=pull(x);return pull(y)}
  function rotL(x){let y=x.right;x.right=y.left;y.left=pull(x);return pull(y)}
  function put(x,t,k){
    if(!x){x={t,a:0,b1:0,b2:0,left:null,right:null,priority:rng()};}
    if(t===x.t){if(k==="A")x.a++;else if(k==="B1")x.b1++;else if(k==="B2")x.b2++;else throw Error("bad kind");}
    else if(t<x.t){x.left=put(x.left,t,k);if(x.left.priority<x.priority)return rotR(x);}
    else{x.right=put(x.right,t,k);if(x.right.priority<x.priority)return rotL(x);}
    return pull(x);
  }
  function insert(t,k){root=put(root,t,k)}
  function countsAt(t){
    let x=root;while(x){if(t===x.t)return [x.a,x.b1,x.b2];x=t<x.t?x.left:x.right;}return [0,0,0]
  }
  function countThrough(t){
    let x=root,n=0;while(x){if(t<x.t)x=x.left;else{n+=(x.left?x.left.count:0)+x.a+x.b1+x.b2;x=x.right;}}return n;
  }
  function range(lo,hi){
    if(hi<lo)return I;
    let cursor=lo,acc=I;
    function append(a,b,block){
      if(a<cursor||b<a)throw Error("range order");
      acc=compose(compose(acc,gap(a-cursor)),block);cursor=b+1n;
    }
    function walk(x){
      if(!x||x.hi<lo||x.lo>hi)return;visits++;
      if(lo<=x.lo&&x.hi<=hi){append(x.lo,x.hi,x.block);return;}
      walk(x.left);if(lo<=x.t&&x.t<=hi)append(x.t,x.t,x.ev);walk(x.right);
    }
    walk(root);return compose(acc,gap(hi+1n-cursor));
  }
  function death(t,w){
    let time=t,value=w,result=null;
    function emptyUntil(end){
      if(end<=time)return true;
      let k=end-time,h=gap(k);
      if(value<h.L){
        let q=(value-2n)/3n+1n;
        result={time:time+q,kind:kind(value-3n*(q-1n),0,0,0)};
        return false;
      }
      value-=h.B;time=end;return true;
    }
    function walk(x){
      if(!x||x.hi<=time||result)return;visits++;
      if(x.lo>time){
        if(!emptyUntil(x.lo-1n))return;
        if(value>=x.block.L){value=(value<<x.block.d)-x.block.B;time=x.hi;return;}
      }
      walk(x.left);if(result)return;
      if(x.t>time){
        if(!emptyUntil(x.t-1n))return;
        if(value<x.ev.L){result={time:x.t,kind:kind(value,x.a,x.b1,x.b2)};return;}
        value=(value<<x.ev.d)-x.ev.B;time=x.t;
      }
      walk(x.right);
    }
    walk(root);
    if(result)return result;
    let q=(value-2n)/3n+1n;
    return {time:time+q,kind:kind(value-3n*(q-1n),0,0,0)};
  }
  function build(N,T,keepRows=true){
    if(root)throw Error("build uses a fresh index");
    if(N<1||T<BigInt(N-1))throw Error("target before last birth");
    const schedule=[],out=[];let credit=0n,ancestry=0n,maxBits=0,kindCounts={A:0,B1:0,B2:0},maxRank=0;
    for(let i=0;i<N;i++){
      const t=BigInt(i),counts=countsAt(t),{w,v}=birth(...counts),r=BigInt(i-countThrough(t)),end=death(t,w);
      if(end.time<=t)throw Error("death before birth");
      const alive=end.time>T,h=alive?T:end.time-1n,block=range(t+1n,h);
      if(w<block.L||block.d>r)throw Error("partial map/rank inconsistency");
      const wt=(w<<block.d)-block.B,rank=r-block.d;
      credit+=((w+v)<<r)-(block.C<<rank);ancestry++;
      if(alive){
        if(rank!==BigInt(out.length)||(credit>>rank)<<rank!==credit)throw Error("weighted credit not integral");
        const z=credit>>rank,vT=z-wt;
        if(vT<0n)throw Error("negative v");
        out.push({id:i,w:wt,v:vT,c:ancestry});credit=0n;ancestry=0n;
      }
      if(keepRows)schedule.push({id:i,birth:t,w,v,death:end.time,kind:end.kind});
      maxBits=Math.max(maxBits,end.time.toString(2).length);maxRank=Math.max(maxRank,Number(r));kindCounts[end.kind]++;
      insert(end.time,end.kind);
    }
    return {rows:out,schedule,pendingCredit:credit,pendingAncestry:ancestry,kindCounts,maxBits,maxRank,visits};
  }
  return {build,insert,death,range,countsAt,countThrough,compose,gap,event,birth,kind,params};
}

function directPrefix(N,T){
  let xs=[{id:0,w:5n,v:4n,c:1n}],t=0n,schedule=new Map(),births=[{w:5n,v:4n}];
  function step(makeBirth){
    let f=1n,g=1n,j=1n,ra=0n,rb=0n,ca=0n,cb=0n,out=[];t++;
    for(const {id,w,v,c} of xs){
      const va=f*(v+2n)+ra;
      if(w===2n){schedule.set(id,{time:t,kind:"A"});ra=va;ca+=c;f*=2n;continue;}
      let wa=f*(w-2n),an=c+ca;ra=ca=0n;
      if(wa===1n||wa===2n&&g===j){schedule.set(id,{time:t,kind:wa===1n?"B1":"B2"});rb+=g*(va+wa);cb+=an;g*=2n;if(wa===2n)j*=2n;continue;}
      out.push({id,w:g*wa-g-j+1n,v:g*va+g+j+rb-2n,c:an+cb});rb=cb=0n;
    }
    if(makeBirth){
      if(ra||rb||ca||cb)throw Error("terminal carry");
      const w=1n+2n*f*g+g+j,v=4n*f*g+g+j-2n;
      births.push({w,v});out.push({id:Number(t),w,v,c:1n});
    }
    xs=out;
  }
  while(t<BigInt(N-1))step(true);
  while(t<T&&xs.length){
    let mn=xs.reduce((a,x)=>x.w<a?x.w:a,xs[0].w),k=(mn-2n)/3n;
    if(k>T-t)k=T-t;
    if(k){for(let x of xs){x.w-=3n*k;x.v+=2n*k;}t+=k;}
    if(t<T)step(false);
  }
  return {rows:xs,schedule,births};
}

function verify(){
  const cases=[[1,0n],[2,1n],[30,29n],[100,99n],[128,2n**100n],[200,2n**200n],[400,399n],[511,2n**20n],[2048,2047n]];
  let comparedRows=0,comparedDeaths=0,completeSchedules=0,maxDeathBits=0;
  for(const [N,T] of cases){
    let a=createDeathIndex().build(N,T),b=directPrefix(N,T);
    if(a.rows.length!==b.rows.length||a.rows.some((x,i)=>{let y=b.rows[i];return x.id!==y.id||x.w!==y.w||x.v!==y.v||x.c!==y.c;}))throw Error("paired endpoint mismatch "+N+" "+T);
    comparedRows+=a.rows.length;
    for(let x of a.schedule){
      let y=b.births[x.id];if(x.w!==y.w||x.v!==y.v)throw Error("birth mismatch");
      let d=b.schedule.get(x.id);
      if(d){if(x.death!==d.time||x.kind!==d.kind)throw Error("death mismatch");comparedDeaths++;}
      else if(x.death<=T)throw Error("missing death");
    }
    // Complete the finite-prefix deletion schedule independently by choosing
    // a horizon after its maximum predicted deletion time.
    const max=a.schedule.reduce((v,x)=>x.death>v?x.death:v,0n),c=directPrefix(N,max);
    if(c.rows.length!==0||c.schedule.size!==N)throw Error("incomplete direct deletion");
    for(let x of a.schedule){let y=c.schedule.get(x.id);if(x.death!==y.time||x.kind!==y.kind)throw Error("late death mismatch");}
    completeSchedules+=N;maxDeathBits=Math.max(maxDeathBits,a.maxBits);
  }
  return {cases:cases.length,comparedRows,comparedDeaths,completeSchedules,maxDeathBits};
}
if(typeof module!=='undefined')module.exports={createDeathIndex,directPrefix,verify};
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(verify()));
