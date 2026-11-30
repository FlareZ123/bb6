"use strict";
// Exact hash-consed straight-line G16 carry-stream transducer.
function compressedG16({limit=500000,onEvent=()=>{},onLevel=()=>{}}={}){
  // Interned straight-line words. Carry-free blocks retain duration and total
  // additions; this is enough at any cut immediately after a carry.
  const intern=new Map(), memo=new Map(); let serial=0,work=0,hits=0;
  function node(key,obj){
    let v=intern.get(key);if(v)return v;
    if(serial>=limit)throw Error("node budget "+serial);
    v={...obj,id:serial++};intern.set(key,v);return v;
  }
  function free(len,add=0n){return node(`f:${len}:${add}`,{type:0,len,add,n:0n});}
  function carry(k){return node(`k:${k}`,{type:1,len:1n,k,n:1n,firstAt:0n,firstAdd:0n,firstK:k});}
  const empty=free(0n);
  function cat(a,b){
    if(!a.len)return b;if(!b.len)return a;
    if(!a.n&&!b.n)return free(a.len+b.len,a.add+b.add);
    return node(`c:${a.id}:${b.id}`,{type:2,a,b,len:a.len+b.len,n:a.n+b.n,
      firstAt:a.n?a.firstAt:a.len+b.firstAt,
      firstAdd:a.n?a.firstAdd:a.add+b.firstAdd,
      firstK:a.n?a.firstK:b.firstK});
  }
  function run(w,x){
    if(!w.n)return [x+w.add,free(w.len)];
    let key=`${w.id}:${x}`,r=memo.get(key);
    if(r){hits++;return r;}
    if(++work>limit)throw Error("transduction budget "+work);
    if(w.type===1){
      const z=x+w.k;if(z<0n)throw Error("invalid ordinary input");
      r=z%2n?[ (z+9n)/2n,free(1n,(z+3n)/2n) ]:[z/2n+2n,carry(z/2n-2n)];
    }else{
      const [y,u]=run(w.a,x),[z,v]=run(w.b,y);r=[z,cat(u,v)];
    }
    memo.set(key,r);return r;
  }
  // The only permitted cut is immediately after an actual carry (or at zero).
  // Thus no unknown individual addition timing inside a free block is needed.
  function suffix(w,off){
    if(!off)return w;
    if(off===w.len)return empty;
    if(off<0n||off>w.len||w.type!==2)throw Error("illegal cut");
    return off<w.a.len?cat(suffix(w.a,off),w.b):suffix(w.b,off-w.a.len);
  }
  function lift(s,x){
    let p;[x,p]=run(s.p,x);
    if(!s.q.n)return {p,q:free(s.q.len)};
    const seen=new Map(),pieces=[];
    for(let i=0;i<10000;i++){
      if(seen.has(x)){
        const j=seen.get(x);let q=empty;
        for(let k=0;k<j;k++)p=cat(p,pieces[k]);
        for(let k=j;k<i;k++)q=cat(q,pieces[k]);
        onLevel({period:q.len,carries:q.n,cycle:i-j,prefix:p.len,work,nodes:serial,hits});
        return {p,q};
      }
      seen.set(x,i);let w;[x,w]=run(s.q,x);pieces.push(w);
    }
    throw Error("cycle budget");
  }
  function first(s,x){
    if(s.p.n)return {dt:s.p.firstAt+1n,Q:x+s.p.firstAdd+s.p.firstK+4n};
    if(s.q.n)return {dt:s.p.len+s.q.firstAt+1n,Q:x+s.p.add+s.q.firstAdd+s.q.firstK+4n};
    return null;
  }
  function after(s,off){
    if(off<=s.p.len)return {p:suffix(s.p,off),q:s.q};
    const rem=(off-s.p.len)%s.q.len;
    return {p:rem?suffix(s.q,rem):empty,q:s.q};
  }
  function solve(n){
    let s=lift({p:empty,q:carry(2n)},9n),x=10n,t=0n,m=2;
    for(let i=0;i<n;i++){
      const f=first(s,x);if(!f){onEvent({trap:true,t,m,work,nodes:serial,hits});return;}
      t+=f.dt;let odd=f.Q,v=0;
      while(odd>0n&&odd%2n===0n){odd/=2n;v++;}
      onEvent({i:i+1,t,P:f.Q-2n,m,v,odd,hit:odd===1n,period:s.q.len,periodCarries:s.q.n,prefixCarries:s.p.n,work,nodes:serial,hits});
      if(odd<=1n||i+1===n)return;
      s=after(s,f.dt);
      let y=f.Q;for(let j=0;j<v;j++){y/=2n;s=lift(s,y);m++;}
      s=lift(s,(odd+5n)/2n);m++;x=(odd-1n)/2n;
    }
  }
  return {solve};
}
if(require.main===module){const stringify=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);compressedG16({limit:Number(process.env.G16_NODE_LIMIT||500000),onEvent:r=>console.log(stringify(r))}).solve(Number(process.argv[2]||60));}
module.exports={compressedG16};
