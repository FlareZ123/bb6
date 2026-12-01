"use strict";
// Exact bounded G16 five-residue reuse with lazy adjacent-state raw edits.
function createAdjacentG16(options = {}) {
  const maxNodes = options.maxNodes ?? 2_000_000;
  let nextId = 0, groupNodes = 0, rawNodes = 0;
  let groupIntern = new Map(), rawIntern = new Map();
  let stats = {canonical:0, arbitrary:0, directSteps:0, splices:0, suffixDrops:0, normalized:0, adjacentSplices:0, rawEditVisits:0, flips:0};
  const check=(p,m)=>{if(!p)throw Error(m)};
  const max=(a,b)=>a>b?a:b;
  const mod5=a=>((a%5n)+5n)%5n;
  const emptyG={id:nextId++,n:0n,time:0n,mass:0n,maxS:0n,h:0};
  const emptyR={id:nextId++,n:0n,time:0n,mass:0n,active:0n,h:0};
  function intern(map,key,make,kind){
    if(map.has(key))return map.get(key);
    check(groupNodes+rawNodes<maxNodes,"grammar node cap");
    const w={id:nextId++,...make()};
    map.set(key,w);
    if(kind==="g")groupNodes++;else rawNodes++;
    return w;
  }
  function leaf(s,dt=1n){
    s=BigInt(s);dt=BigInt(dt);
    check(s>=0n&&dt>0n,"invalid grouped carry");
    return intern(groupIntern,`l:${s}:${dt}`,()=>({n:1n,time:dt,mass:s+6n,maxS:s,h:1,s}),"g");
  }
  function cat(a,b){
    if(!a.n)return b;if(!b.n)return a;
    return intern(groupIntern,`c:${a.id}:${b.id}`,()=>({n:a.n+b.n,time:a.time+b.time,mass:a.mass+b.mass,maxS:max(a.maxS,b.maxS),h:1+Math.max(a.h,b.h),a,b}),"g");
  }
  function rawLeaf(dt,active,mass){
    return intern(rawIntern,`l:${dt}:${active?1:0}:${mass}`,()=>({n:1n,time:dt,mass,active:active?1n:0n,h:1,isCarry:active}),"r");
  }
  function rawCat(a,b){
    if(!a.n)return b;if(!b.n)return a;
    return intern(rawIntern,`c:${a.id}:${b.id}`,()=>({n:a.n+b.n,time:a.time+b.time,mass:a.mass+b.mass,active:a.active+b.active,h:1+Math.max(a.h,b.h),a,b}),"r");
  }
  function flipRaw(w){
    if(!w.n)return w;
    if(w.flipOf)return w.flipOf;
    if(w.n===1n)return rawLeaf(w.time,!w.isCarry,w.mass);
    return intern(rawIntern,`f:${w.id}`,()=>{stats.flips++;return {n:w.n,time:w.time,mass:w.mass,active:w.n-w.active,h:w.h,flipOf:w};},"r");
  }
  function rawChildren(w){
    check(w.n>1n,"raw leaf children");
    if(w.flipOf){
      // Flip wrappers never nest: flipRaw cancels an existing wrapper.
      return [flipRaw(w.flipOf.a),flipRaw(w.flipOf.b)];
    }
    return [w.a,w.b];
  }
  // The reference is lower for sign=+1 and upper for sign=-1.
  // Descend only toward its first opposite-type signal; every completed
  // homogeneous sibling is edited by a constant-size lazy flip.
  function editAdjacent(w,sign){
    check(sign===1||sign===-1,"bad adjacent sign");
    const homogeneous=u=>sign===1?u.active===u.n:u.active===0n;
    let path=[],u=w,gap=true;
    for(;;){
      stats.rawEditVisits++;
      if(homogeneous(u)){u=flipRaw(u);break;}
      if(u.n===1n){
        const m=u.mass+5n*BigInt(sign);
        check(m>=0n,"negative edited mass");
        u=rawLeaf(u.time,!u.isCarry,m);gap=false;break;
      }
      const [a,b]=rawChildren(u);
      if(homogeneous(a)){path.push([true,flipRaw(a)]);u=b;}
      else {path.push([false,b]);u=a;}
    }
    while(path.length){const [left,v]=path.pop();u=left?rawCat(v,u):rawCat(u,v);}
    return {out:u,gap};
  }
  function rawLeaves(w,limit=100000){
    const stack=[w],xs=[];
    while(stack.length){const u=stack.pop();if(!u.n)continue;
      if(u.n===1n){check(xs.length<limit,"raw leaf limit");xs.push([u.time,u.isCarry,u.mass]);}
      else {const [a,b]=rawChildren(u);stack.push(b,a);}
    }
    return xs;
  }
  function balanced(xs,combine,empty){
    let a=xs.slice();if(!a.length)return empty;
    while(a.length>1){let b=[];for(let i=0;i<a.length;i+=2)b.push(i+1<a.length?combine(a[i],a[i+1]):a[i]);a=b;}
    return a[0];
  }
  function list(xs){return balanced(xs.map(x=>leaf(x[0],x[1]??1n)),cat,emptyG);}
  function drop(w,k,combine,empty,children=u=>[u.a,u.b]){
    check(k>=0n&&k<=w.n,"bad suffix cut");
    if(k===0n)return w;if(k===w.n)return empty;
    let rights=[];
    while(k>0n){
      check(w.n>1n,"cut not internal");
      const [a,b]=children(w);
      if(k<a.n){rights.push(b);w=a;}
      else if(k===a.n){w=b;k=0n;}
      else{k-=a.n;w=b;}
    }
    while(rights.length)w=combine(w,rights.pop());
    return w;
  }
  function firstLeaves(w,limit){
    let todo=[w],xs=[];
    while(todo.length&&xs.length<limit){let u=todo.pop();if(!u.n)continue;if(u.a){todo.push(u.b,u.a);}else xs.push(u);}
    return xs;
  }
  function step(x,w,emit){
    check(x>=3n,"invalid ordinary state");
    const r=x+w.s, odd=r%2n===1n;
    let y=odd?(r+9n)/2n:r/2n+2n;
    let m=odd?(r+3n)/2n:r/2n+4n;
    if(emit)check(y+m===x+w.mass,"flux");
    stats.directSteps++;
    return [y,emit?rawLeaf(w.time,!odd,m):null];
  }
  function prepare(M){
    M=BigInt(M);check(M>=9n,"small cap");
    const H=M.toString(2).length;
    const cache=new Map(), prefixCache=new Map(), references=new Map();
    function pre(w){
      if(!prefixCache.has(w.id))prefixCache.set(w.id,firstLeaves(w,H));
      return prefixCache.get(w.id);
    }
    function query(w,x){
      x=BigInt(x);
      check(x>=3n&&x<=M&&w.maxS+9n<=M,"transduction cap");
      if(!w.n)return {end:x,out:emptyR};
      const key=`${w.id}:${x}`;
      if(cache.has(key))return cache.get(key);
      stats.arbitrary++;
      const prefix=pre(w),refs=references.get(w.id)??[];
      let y=x,states=[x],emitted=[],t=0;
      const ref=refs.find(r=>mod5(r.states[0])===mod5(x));
      // One actual trajectory per residue. Once the logarithmic prefix
      // finishes, its suffix differs from the query by at most one gap.
      for(let u of prefix){
        const [v,e]=step(y,u,true);y=v;states.push(y);emitted.push(e);t++;
        if(ref&&ref.states[t]===y)break;
      }
      let result;
      if(ref){
        stats.splices++;
        let tail=ref.suffixes.get(t);
        if(!tail){tail=drop(ref.out,BigInt(t),rawCat,emptyR,rawChildren);ref.suffixes.set(t,tail);stats.suffixDrops++;}
        const delta=y-ref.states[t];
        check(delta===0n||delta===5n||delta===-5n,"adjacent suffix bound");
        let end=ref.end;
        if(delta){
          stats.adjacentSplices++;
          const edited=editAdjacent(tail,delta>0n?1:-1);
          tail=edited.out;if(edited.gap)end+=delta;
        }
        result={end,out:rawCat(balanced(emitted,rawCat,emptyR),tail)};
      }else if(w.n<=BigInt(H)){
        result={end:y,out:balanced(emitted,rawCat,emptyR)};
      }else{
        // Each long node is expanded at most five times, once per residue.
        check(refs.length<5,"five-residue suffix class bound");
        stats.canonical++;
        const a=query(w.a,x),b=query(w.b,a.end);
        result={end:b.end,out:rawCat(a.out,b.out)};
        refs.push({...result,states,suffixes:new Map()});
        references.set(w.id,refs);
      }
      check(result.out.n===w.n&&result.out.time===w.time&&result.out.mass+result.end===w.mass+x,"spliced metadata");
      cache.set(key,result);
      return result;
    }
    return {M,H,query,cache,prefixCache,references};
  }
  const shiftCache=new Map(), normCache=new Map();
  function shiftFirst(w,dt,add){
    if(!dt&&!add)return w;
    check(w.n>0n&&dt>=0n&&add>=0n,"bad first carry shift");
    const key=`${w.id}:${dt}:${add}`;
    if(shiftCache.has(key))return shiftCache.get(key);
    let u=w,rights=[];
    while(u.a){rights.push(u.b);u=u.a;}
    let v=leaf(u.s+add,u.time+dt);
    while(rights.length)v=cat(v,rights.pop());
    shiftCache.set(key,v);
    return v;
  }
  function word(g=emptyG,tailTime=0n,tailMass=0n){
    check(tailTime>=0n&&tailMass>=0n,"invalid tail");
    return {g,tailTime,tailMass,time:g.time+tailTime,mass:g.mass+tailMass};
  }
  function append(a,b){
    if(!b.g.n)return word(a.g,a.tailTime+b.tailTime,a.tailMass+b.tailMass);
    return word(cat(a.g,shiftFirst(b.g,a.tailTime,a.tailMass)),b.tailTime,b.tailMass);
  }
  function normalize(w){
    if(!w.n)return word();
    if(normCache.has(w.id))return normCache.get(w.id);
    // Iterative postorder: a repeated logical word may have a very deep DAG.
    const stack=[[w,false]];
    while(stack.length){
      let [u,done]=stack.pop();
      if(normCache.has(u.id))continue;
      if(!u.active){
        normCache.set(u.id,word(emptyG,u.time,u.mass));stats.normalized++;continue;
      }
      if(u.n===1n){
        normCache.set(u.id,word(leaf(u.mass-6n,u.time)));stats.normalized++;continue;
      }
      const [a,b]=rawChildren(u);
      if(!done){stack.push([u,true]);if(!normCache.has(b.id))stack.push([b,false]);if(!normCache.has(a.id))stack.push([a,false]);continue;}
      const v=append(normCache.get(a.id),normCache.get(b.id));
      check(v.g.n===u.active&&v.time===u.time&&v.mass===u.mass,"normalized metadata");
      normCache.set(u.id,v);stats.normalized++;
    }
    return normCache.get(w.id);
  }
  function run(w,x,ctx){
    if(!ctx)ctx=prepare(max(x,w.g.maxS+9n));
    let r=ctx.query(w.g,x);
    const o=normalize(r.out);
    const out=word(o.g,o.tailTime+w.tailTime,o.tailMass);
    const end=r.end+w.tailMass;
    check(end+out.mass===x+w.mass&&out.time===w.time,"timed word conservation");
    return [end,out];
  }
  function lift(s,x){
    let p;[x,p]=run(s.p,x);
    if(!s.q.g.n)return {p,q:word(emptyG,s.q.time,0n)};
    // A cap for all grouped starts of the periodic block. One carry
    // contracts the state by half; all further additions are paid by mass.
    const M=max(max(x,3n*s.q.mass+9n),s.q.g.maxS+9n);
    const ctx=prepare(M),seen=new Map(),pieces=[];
    for(let i=0;i<10_000;i++){
      if(seen.has(x)){
        let q=word(),j=seen.get(x);
        for(let k=0;k<j;k++)p=append(p,pieces[k]);
        for(let k=j;k<i;k++)q=append(q,pieces[k]);
        check(q.time===BigInt(i-j)*s.q.time&&q.mass===BigInt(i-j)*s.q.mass,"period mass");
        return {p,q};
      }
      check(x<=M,"period boundary cap");
      seen.set(x,i);
      let o;[x,o]=run(s.q,x,ctx);pieces.push(o);
    }
    throw Error("period cap");
  }
  function first(s,x){
    let w=s.p.g.n?s.p:s.q.g.n?s.q:null;
    if(!w)return null;
    let a=firstLeaves(w.g,1)[0],isQ=w===s.q;
    return {dt:a.time+(isQ?s.p.time:0n),Q:x+(isQ?s.p.tailMass:0n)+a.s+4n,isQ};
  }
  function after(s,f){
    const w=f.isQ?s.q:s.p;
    return {p:word(drop(w.g,1n,cat,emptyG),w.tailTime,w.tailMass),q:s.q};
  }
  function solve(n,onEvent=()=>{}){
    let s=lift({p:word(),q:word(leaf(2n))},9n),x=10n,t=0n,m=2;
    for(let i=0;i<n;i++){
      const f=first(s,x);
      if(!f){onEvent({trap:true,t,m,...metrics()});return;}
      t+=f.dt;let odd=f.Q,v=0;
      while(odd>0n&&odd%2n===0n){odd/=2n;v++;}
      onEvent({i:i+1,t,P:f.Q-2n,m,v,odd,hit:odd===1n,period:s.q.time,periodCarries:s.q.g.n,prefixCarries:s.p.g.n,...metrics()});
      if(odd<=1n||i+1===n)return;
      s=after(s,f);let y=f.Q;
      for(let j=0;j<v;j++){y/=2n;s=lift(s,y);m++;}
      s=lift(s,(odd+5n)/2n);m++;x=(odd-1n)/2n;
    }
  }
  function metrics(){return {groupNodes,rawNodes,...stats};}
  return {leaf,cat,list,word,append,drop:(w,k)=>drop(w,k,cat,emptyG),firstLeaves,prepare,normalize,run,lift,solve,metrics,emptyG,emptyR,rawLeaf,rawCat,rawLeaves,flipRaw,editAdjacent};
}
if(typeof module!=="undefined")module.exports={createAdjacentG16};
if(typeof require!=="undefined"&&require.main===module){let n=Number(process.argv[2]||20);createAdjacentG16().solve(n,r=>console.log(JSON.stringify(r,(_,v)=>typeof v==="bigint"?v.toString():v)));}
