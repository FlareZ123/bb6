// Exact-integer experimental recursive continuation block search.
function recursiveBlocks(startZ,startS,target,opts={}){
  const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,mod=(a,m)=>(a%m+m)%m;
  const MAP={D:[3n,-1n,2n,-3n],A:[12n,1n,0n,6n],B:[19n,1n,0n,-3n],C:[16n,1n,0n,10n],E:[7n,0n,0n,2n],F:[8n,1n,0n,2n],U:[7n,0n,2n,-4n],V:[11n,0n,2n,-8n],W:[13n,1n,0n,7n],X:[20n,1n,0n,-2n]};
  const NEED={D:[[-1n,2n,-4n]],A:[[1n,-1n,-6n],[0n,1n,-1n],[0n,-1n,1n]],B:[[1n,-1n,-6n],[0n,1n,-1n],[0n,-1n,1n]],C:[[1n,-1n,-6n],[0n,1n,-3n],[0n,-1n,3n]],E:[[1n,-1n,-6n],[0n,1n,-3n],[0n,-1n,3n]],F:[[0n,1n,-5n],[-1n,2n,-1n],[1n,-2n,1n]],U:[[0n,1n,-5n],[1n,-2n,-1n]],V:[[0n,1n,-5n],[1n,-2n,-1n]],W:[[1n,-2n,2n]],X:[[1n,-2n,2n]]};
  function letter(s,b){let a=s-b;if(a<6n||a%2n||b<1n)throw Error("invariant");if(b===a+3n)return null;if(b>a+3n)return "D";if(b===1n)return a%4n===2n?"A":"B";if(b===3n)return a%4n===2n?"C":"E";if(b%2n)return b===a+1n?"F":mod(a-b+5n,4n)===2n?"U":"V";return mod(a-b,4n)===2n?"W":"X"}
  const term=l=>"ABCFWX".includes(l), zOf=l=>"ACFW".includes(l)?6n:22n;
  const BIG=1n<<120n, cache=new Map(), sweepCache=new Map();
  let stats={nodes:0,hits:0,misses:0,prunes:0,guards:0,peakGuards:0,rootBlocks:0,leafRounds:0n,sweeps:0,detours:0,cacheEntries:0,ops:0};
  const maxNodes=opts.maxNodes??3000,maxChildren=opts.maxChildren??8,maxDepth=opts.maxDepth??512,maxCache=opts.maxCache??100000;
  function lval(f,p){return f[0]*p.s+f[1]*p.b+f[2]*p.g+f[3]}
  function shift(p,y){return {s:p.s+y,b:p.b+p.g*y,g:p.g,c:p.c}}
  function move(p,l){let [d,x,y,c]=MAP[l];return {s:p.s+d,b:x*p.s+y*p.b+c,g:x+y*p.g,c:p.c+d}}
  function pulled(f,l){let [d,x,y,c]=MAP[l], [a,b,g,k]=f;return [a+b*x,b*y,g*y,k+a*d+b*c+g*x]}
  function shifted(f,y){let [a,b,g,k]=f;return [a,b,g+b*y,k+a*y]}
  function atGuard(f,y){return [f[0],f[1],f[1]*y,f[2]+f[0]*y]}
  function branchGuard(p,l,cap){let hi=cap;for(let f of NEED[l]){let v=f[0]*p.s+f[1]*p.b+f[2],m=f[0]+f[1]*p.g;if(v<0n)throw Error("invalid guard");if(m<0n)hi=min(hi,v/(-m));}return hi-hi%4n}
  function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a}
  function norm(f){let k=f.reduce((a,b)=>gcd(a,b),0n);return k>1n?f.map(x=>x/k):f}
  const Q=256n;
  function box(p){let w=p.s*Q/p.g,bits=w.toString(2).length,unit=1n<<BigInt(Math.max(0,bits-(opts.wide?6:12)));let wl=w-w%unit,wh=wl+unit;let gm=1n<<BigInt(p.g.toString(2).length-1);return {wl,wh,gm};}
  // A rectangular normalized (S/g,b/g) box, with an explicit positive
  // g interval, implies most pulled guards by exact corner arithmetic.
  // Residual guards are retained verbatim; singleton fallback is exact.
  function prune(lines,p){
    const unique=[],seen=new Set();
    for(let f0 of lines){let f=norm(f0),k=f.join(",");if(seen.has(k))continue;seen.add(k);if(lval(f,p)<0n)throw Error("unsound pulled guard");unique.push(f)}
    let gm=1n<<BigInt(p.g.toString(2).length-1),gx=2n*gm-1n,best=null;
    function implies(f,bx){
      let [a,b,g,k]=f, v=a*(a>=0n?bx.wl:bx.wh)+b*(b>=0n?bx.bl:bx.bh)+g*bx.q;
      return v*(v>=0n?bx.gm:bx.gx)+k*bx.q>=0n;
    }
    for(let bits of [0,4,8,12,16,20,24,32,48,64]){
      let q=1n<<BigInt(bits),wl=p.s*q/p.g,bl=p.b*q/p.g;
      let bx={q,wl,wh:wl+1n,bl,bh:bl+1n,gm,gx};
      let residual=unique.filter(f=>!implies(f,bx));
      if(!best||residual.length<best.residual.length)best={bx,residual};
      if(residual.length<=8)break;
    }
    if(best.residual.length>32){
      // Exact-ratio singleton: no discarded condition can become false.
      let bx={q:p.g,wl:p.s,wh:p.s,bl:p.b,bh:p.b,gm:p.g,gx:p.g};
      if(unique.some(f=>!implies(f,bx)))throw Error("invalid singleton box");
      best={bx,residual:[]};stats.singleton=(stats.singleton??0)+1;
    }
    const b=best.bx;
    let out=best.residual.concat([[b.q,0n,-b.wl,0n],[-b.q,0n,b.wh,0n],
      [0n,b.q,-b.bl,0n],[0n,-b.q,b.bh,0n],[0n,0n,1n,-b.gm],[0n,0n,-1n,b.gx]].map(norm));
    stats.prunes+=unique.length-best.residual.length;stats.guards+=out.length;stats.peakGuards=Math.max(stats.peakGuards,out.length);return {lines:out,box:b,extra:best.residual};
  }
  // Wide, skew-preserving region: the normalized rectangle proves the
  // rank/slope residual of a same-sign half-plane comparison.  Keep the
  // tightest bounds at the sample, then only discard directly dominated
  // guards (no unrecorded implication chain).
  function pruneWide(lines,p){
    const unique=[],seen=new Set();
    for(let f0 of lines){let f=norm(f0),k=f.join(",");if(seen.has(k))continue;seen.add(k);if(lval(f,p)<0n)throw Error("unsound pulled guard");unique.push(f)}
    const abs=x=>x<0n?-x:x;
    let gm=1n<<BigInt(p.g.toString(2).length-1),gx=2n*gm-1n,best=null;
    function implies(f,bx){
      let [a,b,g,k]=f, v=a*(a>=0n?bx.wl:bx.wh)+b*(b>=0n?bx.bl:bx.bh)+g*bx.q;
      return v*(v>=0n?bx.gm:bx.gx)+k*bx.q>=0n;
    }
    function dom(h,f,bx){
      if(h[1]*f[1]<=0n)return false;
      let u=abs(h[1]),v=abs(f[1]);
      return implies([u*f[0]-v*h[0],0n,u*f[2]-v*h[2],u*f[3]-v*h[3]],bx);
    }
    const ratioBits=Math.max(1,(p.s/p.g).toString(2).length);
    for(let bits of [4,8,12,16,20,24,32,48,64]){
      let q=1n<<BigInt(Math.max(0,bits-ratioBits)), ws=p.s*q/p.g, bs=p.b*q/p.g;
      let wunit=1n<<BigInt(Math.max(0,ws.toString(2).length-bits)),
          bunit=1n<<BigInt(Math.max(0,bs.toString(2).length-bits));
      let wl=ws-ws%wunit,bl=bs-bs%bunit;
      let bx={q,wl,wh:wl+wunit,bl,bh:bl+bunit,gm,gx};
      let residual=unique.filter(f=>!implies(f,bx));
      const yy=residual.filter(f=>f[1]!==0n),out=residual.filter(f=>f[1]===0n);
      yy.sort((f,h)=>{let a=lval(f,p)*abs(h[1]),b=lval(h,p)*abs(f[1]);return a<b?-1:a>b?1:0});
      let keep=[];
      for(let f of yy)if(!keep.some(h=>dom(h,f,bx)))keep.push(f);
      residual=out.concat(keep);
      if(!best||residual.length<best.residual.length)best={bx,residual};
      if(residual.length<=10)break;
    }
    if(best.residual.length>100){
      let bx={q:p.g,wl:p.s,wh:p.s,bl:p.b,bh:p.b,gm:p.g,gx:p.g};
      if(unique.some(f=>!implies(f,bx)))throw Error("invalid singleton box");
      best={bx,residual:[]};stats.singleton=(stats.singleton??0)+1;
    }
    const b=best.bx;
    let out=best.residual.concat([[b.q,0n,-b.wl,0n],[-b.q,0n,b.wh,0n],
      [0n,b.q,-b.bl,0n],[0n,-b.q,b.bh,0n],[0n,0n,1n,-b.gm],[0n,0n,-1n,b.gx]].map(norm));
    stats.prunes+=unique.length-best.residual.length;stats.guards+=out.length;stats.peakGuards=Math.max(stats.peakGuards,out.length);return {lines:out,box:b,extra:best.residual};
  }
  function sweep(z,s){let key=z+":"+mod(s,4n),old=sweepCache.get(key)??[];for(let q of old){if(q.lo<=s&&s<=q.hi)return q}
    let p={s,b:s-z,g:1n,c:0n},lo=0n,hi=BIG,w="";
    for(let i=0;i<10000;i++){let l=letter(p.s,p.b);if(l===null)return null;
      for(let f of NEED[l]){let v=f[0]*p.s+f[1]*p.b+f[2],k=f[0]+f[1]*p.g;if(v<0n)throw Error("sweep guard");if(k>0n)lo=max(lo,s-v/k);if(k<0n)hi=min(hi,s+v/(-k))}
      p=move(p,l);w+=l;if(term(l)){lo+=mod(s-lo,4n);hi-=mod(hi-s,4n);let q={lo,hi,d:p.s-s,z:zOf(l),w};if(old.length>2000)old=[];old.push(q);sweepCache.set(key,old);stats.sweeps++;return q;}
    }return null;
  }
  function detour(z,s){let q=sweep(28n-z,s);if(!q||q.z!==z)return null;return q;}
  function key(p,z,env){let bb=box(p);return [z,p.c,mod(p.s,4n),mod(p.b,4n),env?.d??-1n,bb.wl,bb.wh].join(":")}
  function valid(r,p,cap,env){if(r.need>cap)return false;let B=p.s-p.c;if(r.detlo!==null&&(!env||B+r.detlo<env.lo||B+r.dethi>env.hi||mod(B+r.detlo,4n)!==mod(env.lo,4n)))return false;return r.lines.every(f=>lval(f,p)>=0n);}
  let seq=0,records=[];
  function build(p,z,cap,env,depth){
    if(depth>maxDepth||stats.nodes>=maxNodes||cap<0n||p.s-p.b<6n||p.b<1n||p.g<1n)return null;
    const k=key(p,z,env),old=cache.get(k)??[];
    for(let r of old){if(valid(r,p,cap,env)){stats.hits++;return r}}
    stats.misses++;stats.nodes++;let offset=0n,need=0n,detlo=null,dethi=null,lines=[],actions=[];
    for(let i=0;i<maxChildren;i++){
      if(offset>cap||stats.nodes>=maxNodes)break;
      let cur=shift(p,offset);if(cur.s-cur.b<6n||cur.b<1n)break;
      let l=letter(cur.s,cur.b);if(l===null)break;
      let lim=branchGuard(cur,l,cap-offset),r;
      if(term(l)){
        let ds=cur.c+MAP[l][0],dlo=null,dhi=null,other=zOf(l)!==z;
        if(other){let B=cur.s-cur.c;if(!env||B+ds<env.lo||B+ds>env.hi||mod(B+ds,4n)!==mod(env.lo,4n))break;lim=min(lim,env.hi-B-ds);dlo=ds;ds+=env.d;stats.detours++}
        if(ds<=0n||ds%4n!==0n)throw Error("bad cycle stride");
        let q=lim/ds+1n,last=(q-1n)*ds;
        if(other)dhi=dlo+last;
        let guards=NEED[l].flatMap(f=>[atGuard(f,0n),atGuard(f,last)]);
        r={d:q*ds,need:last,detlo:dlo,dethi:dhi,lines:guards,action:{kind:"stop",l,q,ds,other}};
        stats.leafRounds+=q;
      }else{
        let child=move(cur,l),cr=build(child,z,lim,env,depth+1);
        if(!cr)break;
        let guards=cr.lines.map(f=>pulled(f,l));
        guards.push(...NEED[l].flatMap(f=>[atGuard(f,0n),atGuard(f,cr.need)]));
        r={d:cr.d,need:cr.need,detlo:cr.detlo,dethi:cr.dethi,lines:guards,action:{kind:"child",l,id:cr.id}};
      }
      if(r.d<=0n||r.need>cap-offset)throw Error("bad subblock");
      need=max(need,offset+r.need);
      if(r.detlo!==null){let x=offset+r.detlo,y=offset+r.dethi;detlo=detlo===null?x:min(detlo,x);dethi=dethi===null?y:max(dethi,y)}
      lines.push(...r.lines.map(f=>shifted(f,offset)));
      lines.push(...[[1n,-1n,-6n],[0n,1n,-1n]].flatMap(f=>[atGuard(f,0n),atGuard(f,r.need)]).map(f=>shifted(f,offset)));
      actions.push({offset,...r.action});offset+=r.d;stats.ops++;
      // Retain every original obligation until the final prune, so direct parent-to-child checks suffice.
    }
    if(!offset)return null;
    const reg=opts.wide?pruneWide(lines,p):prune(lines,p);
    let r={id:seq++,z,c:p.c,rs:mod(p.s,4n),rb:mod(p.b,4n),d:offset,need,detlo,dethi,ds:env?.d??0n,res:z===22n?3n:1n,...reg,actions};
    if(!valid(r,p,cap,env))throw Error("invalid block");
    records.push(r);
    if(stats.cacheEntries<maxCache&&r.d>=16n){old.push(r);old.sort((a,b)=>a.d>b.d?-1:a.d<b.d?1:0);if(old.length>(opts.wide?32:12))old.pop();cache.set(k,old);stats.cacheEntries++}
    return r;
  }
  let z=startZ,s=startS,route=[];
  while(s<target&&stats.nodes<maxNodes&&stats.rootBlocks<(opts.maxRoot??10000)){
    let env=null,p={s,b:s-z,g:1n,c:0n};
    let first=sweep(z,s);
    if(!first){stats.stop="halt/cap";break}
    if(first.z!==z)env=detour(z,s+first.d);
    else {let t=s+mod((z===22n?3n:0n)-s,4n);env=detour(z,t);}
    let r=build(p,z,target-s,env,0);
    if(r&&(r.detlo===null||(env&&s+r.res>=env.lo))){route.push({z,s,d:r.d,id:r.id,env});s+=r.d;stats.rootBlocks++;}
    else{route.push({z,s,d:first.d,w:first.w});s+=first.d;z=first.z;stats.rootBlocks++;}
  }
  return {stats:{...stats,z,s,startS,target,records:records.length,route:route.length},records,route};
}
module.exports={recursiveBlocks};
if(require.main===module){let t=Date.now();let r=recursiveBlocks(BigInt(process.argv[2]??'6'),BigInt(process.argv[3]??'19574889183'),BigInt(process.argv[4]??'1000000000000'),{maxNodes:Number(process.argv[5]??'3000'),wide:process.env.WIDE==='1'});const ser=x=>JSON.stringify(x,(_,v)=>typeof v==='bigint'?v.toString():v,2);console.log(ser({...r.stats,ms:Date.now()-t}));if(process.argv[6])require('node:fs').writeFileSync(process.argv[6],ser(r));}
