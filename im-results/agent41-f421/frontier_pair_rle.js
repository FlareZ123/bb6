// Exact O(number of pair runs) frontier transduction and guarded carry skip.
// Pairs are aligned at the D-head, with optional final bit; trailing zeros trimmed.
function makeRLE(K,V){
  const pairP="10",pairQ="01",pairZ="00";
  function builder(){
    const runs=[];let last="";
    function put(p,n){
      if(n===0n)return;if(n<0n||p.length!==2)throw Error("bad pair run");
      if(runs.length&&runs[runs.length-1][0]===p)runs[runs.length-1][1]+=n;else runs.push([p,n]);
    }
    function bit(b){if(last){put(last+b,1n);last=""}else last=b}
    function pairs(p,n){if(!n)return;if(!last)put(p,n);else{put(last+p[0],1n);put(p[1]+p[0],n-1n);last=p[1]}}
    function add(p,n=1n){
      if(n<0n)throw Error("negative repetition");if(!n)return;
      if(p.length===2)pairs(p,n);
      else if(p.length===1){pairs(p+p,n/2n);if(n%2n)bit(p)}
      else{if(n>10000n)throw Error("non-pair periodic suffix cap");for(let j=0n;j<n;j++)for(const b of p)bit(b)}
    }
    function append(w){for(const [p,n] of w.runs)pairs(p,n);if(w.last)bit(w.last)}
    function finish(trim=true){
      if(trim){
        if(last==="0")last="";
        if(!last){while(runs.length&&runs[runs.length-1][0]==="00")runs.pop();
          if(runs.length&&runs[runs.length-1][0]==="10"){
            const r=runs[runs.length-1];if(--r[1]===0n)runs.pop();last="1";
          }
        }
      }
      return {runs,last,len:runs.reduce((s,r)=>s+2n*r[1],0n)+BigInt(last.length)};
    }
    return {add,append,bit,pairs,finish};
  }
  function parts(ps,trim=true){let b=builder();for(const [p,n] of ps)b.add(p,n);return b.finish(trim)}
  function raw(w){return w.runs.concat(w.last?[[w.last,1n]]:[])}
  function equal(a,b){return a.last===b.last&&a.len===b.len&&a.runs.length===b.runs.length&&a.runs.every((r,i)=>r[0]===b.runs[i][0]&&r[1]===b.runs[i][1])}
  function slice(w,i,n=w.len-i,trim=false){
    if(i<0n||n<0n||i+n>w.len)throw Error("slice bound");
    let b=builder(),end=i+n,at=0n;
    for(const [p,k] of raw(w)){
      let sz=BigInt(p.length),len=sz*k,lo=i>at?i-at:0n,hi=end<at+len?end-at:len;
      if(lo<hi){if(sz===1n)b.add(p,hi-lo);else{
        if(lo%2n){b.bit(p[1]);lo++}
        if(hi>lo){b.pairs(p,(hi-lo)/2n);if((hi-lo)%2n)b.bit(p[0])}
      }}
      at+=len;if(at>=end)break;
    }
    return b.finish(trim);
  }
  function concat(a,b,trim=true){let x=builder();x.append(a);x.append(b);return x.finish(trim)}
  // Prove the finite table condition used by the run skip: every pair
  // transition either terminates or reaches a fixed state; no long cycles.
  function auditTable(){
    let loops=0,maxTransient=0;
    for(let t=0;t<K.edges.length;t++)for(const p of ["00","01","10","11"]){
      let q=t,seen=new Set(),n=0;
      for(;;){
        if(seen.has(q))throw Error("nontrivial pair cycle");
        seen.add(q);let e="",o="",r=q,terminal=false;
        for(const b of p){const z=K.edges[r][+b];if(z.kind!=="scan"){terminal=true;break}e+=z.e;o+=z.o;r=z.next}
        if(terminal){maxTransient=Math.max(maxTransient,n);break}
        if(r===q){if(!["01","10"].includes(e)||!["01","10"].includes(o))throw Error("non-pair cycle output");loops++;maxTransient=Math.max(maxTransient,n);break}
        q=r;n++;
      }
    }
    return {states:K.edges.length,loops,maxTransient};
  }
  const audit=auditTable();
  function frontier(w){
    const padded=concat(w,parts([["0",3n]],false),false),rs=raw(padded);
    let t=0,used=0n,ev=builder(),od=builder(),evQ=0n,odQ=0n,work=0;
    ev.pairs("10",1n);od.pairs("00",1n);
    function emit(b,s,n=1n){for(let i=0;i<s.length;i+=2)b.pairs(s.slice(i,i+2),n)}
    function qs(s){let k=0n;for(let i=0;i<s.length;i+=2)if(s.slice(i,i+2)==="01")k++;return k}
    for(let j=0;j<rs.length;j++){
      const [p,count]=rs[j];let left=count;
      while(left>0n){
        let t0=t,es="",os="";work++;
        for(let l=0;l<p.length;l++){
          const z=K.edges[t][+p[l]];used++;
          if(z.kind==="bad")return {bad:true,cost:used-1n,used,work};
          if(z.kind==="copy"){
            const out=z.parity===0?ev:od,oldQ=z.parity===0?evQ:odQ,extra=z.parity===0?es:os;
            emit(out,extra+z.out);
            const odd=z.parity===1,kind=z.out.endsWith("01")?"d":"e";
            const nQ=oldQ+qs(extra+z.out)-(kind==="d"?1n:0n);
            if(l+1<p.length)out.add(p.slice(l+1));
            out.add(p,left-1n);for(let r=j+1;r<rs.length;r++)out.add(...rs[r]);
            return {bad:false,word:out.finish(),cost:used+2n*(used/2n)+4n*nQ+2n,used,odd,kind,shift:odd?1n:2n,work};
          }
          t=z.next;es+=z.e;os+=z.o;
        }
        emit(ev,es);emit(od,os);evQ+=qs(es);odQ+=qs(os);left--;
        if(t===t0&&left>0n){
          if(es.length!==2||os.length!==2)throw Error("bad fixed pair output");
          emit(ev,es,left);emit(od,os,left);evQ+=qs(es)*left;odQ+=qs(os)*left;used+=BigInt(p.length)*left;left=0n;
        }
      }
    }
    throw Error("missing terminal");
  }
  function principal(w){
    const a=frontier(w);if(a.bad||!a.odd)return a;
    const b=frontier(a.word);if(b.bad)throw Error("odd bounce failed");
    return {...b,kind:a.kind,odd:true,cost:a.cost+b.cost,shift:a.shift+b.shift,work:a.work+b.work,used:a.used};
  }
  function parse(w,limit=w.len){
    const p=slice(w,0n,limit),rs=p.runs;let j=0,k=0n,used=0n;
    function R(z,one=false){if(j>=rs.length||rs[j][0]!==z)return 0n;let n=one?1n:rs[j][1]-k;k+=n;used+=2n*n;if(k===rs[j][1]){j++;k=0n}return n}
    const a=R(pairP),b=R(pairQ),rows=[];
    for(;;){let j0=j,k0=k,u0=used,p0=R(pairP),mark=!!R(pairZ,true);if(!p0&&!mark)break;let q=R(pairQ);if(!mark&&!q){j=j0;k=k0;used=u0;break}rows.push({p:p0,q,mark})}
    return {a,b,rows,used};
  }
  function step(w,limit=w.len){
    let g=parse(w,limit),{a,b,rows,used}=g;
    if(a>=1n&&b>=2n){const k=V.maxRegular(rows);if(k>0n){const s=V.carryBlock(a,b,rows,k);return {word:concat(parts(V.frameParts(s.a,s.b,s.rows),false),slice(w,used)),cost:s.cost,kind:"carry",k,used,rows:rows.length}}}
    const r=frontier(w);return {...r,kind:r.bad?"bad":r.kind+(r.odd?"odd":"even"),rows:rows.length};
  }
  function suffix(w,s){return w.len>=s.len&&equal(slice(w,w.len-s.len,s.len,true),s)}
  function advanceToSuffix(w,s,limit=10000){
    if(!suffix(w,s))throw Error("protected suffix mismatch");
    let cost=0n,trace={},maxRuns=0,maxRows=0;
    for(let j=0;j<limit;j++){
      let i=w.len-s.len,r=step(w,i);trace[r.kind]=(trace[r.kind]||0)+1;
      maxRuns=Math.max(maxRuns,w.runs.length);maxRows=Math.max(maxRows,r.rows);cost+=r.cost;
      if(r.bad||r.used>i)return {status:r.bad?"bad":"touch",j,prior:w,step:r,cost,read:r.used-i,trace,maxRuns,maxRows};
      w=r.word;if(!suffix(w,s))throw Error("untouched suffix changed");
    }
    return {status:"limit",word:w,cost,trace,maxRuns,maxRows};
  }
  return {parts,raw,equal,slice,concat,frontier,principal,parse,step,suffix,advanceToSuffix,audit};
}
function selftest(){
  const K=require("./frontier_backward.js"),V=require("./event_carry.js"),E=require("./frontier_slp.js");
  const R=makeRLE(K,V),e=E.createEngine();let seed=0xF421BE11,n=0,bad=0;
  function rng(k){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%k}
  for(let i=0;i<2000;i++){
    const ps=Array.from({length:1+rng(8)},()=>[["00","01","10","11","0","1"][rng(6)],BigInt(1+rng(20))]);
    const w=R.parts(ps),r=R.frontier(w),s=e.frontier(e.parts(ps));
    if(r.bad!==s.bad||r.cost!==s.cost||r.used!==s.used)throw Error("clock or bad mismatch");
    if(r.bad)bad++;else if(!e.equalParts(s.word,R.raw(r.word))||r.odd!==s.odd||r.kind!==s.kind)throw Error("word mismatch");
    n++;
  }
  return {cases:n,bad,audit:R.audit};
}
if(typeof module!=="undefined")module.exports={makeRLE,selftest};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(selftest()));
