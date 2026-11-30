"use strict";
// G16 transducer with independent carry-rank timing schedules.
function rankGrammarG16({limit=500000,onEvent=()=>{},onLevel=()=>{}}={}){
  // Untimed signal words, plus separately composed schedules of carry ranks.
  let serial=0,mid=0,work=0,hits=0,scount=0;
  const intern=new Map(),masks=new Map(),memo=new Map();
  function node(key,obj){let v=intern.get(key);if(v)return v;if(serial>=limit)throw Error("word budget "+serial);v={...obj,id:serial++};intern.set(key,v);return v;}
  function free(add=0n){return node(`a:${add}`,{type:0,add,n:0n});}
  function carry(k){return node(`k:${k}`,{type:1,k,n:1n,firstAdd:0n,firstK:k});}
  const empty=free();
  function cat(a,b){
    if(a===empty)return b;if(b===empty)return a;
    if(!a.n&&!b.n)return free(a.add+b.add);
    return node(`c:${a.id}:${b.id}`,{type:2,a,b,n:a.n+b.n,
      firstAdd:a.n?a.firstAdd:a.add+b.firstAdd,firstK:a.n?a.firstK:b.firstK});
  }
  function mask(key,obj){let v=masks.get(key);if(v)return v;if(mid>=limit)throw Error("mask budget "+mid);v={...obj,id:mid++};masks.set(key,v);return v;}
  function uniform(len,one=false){return mask(`${one?"y":"n"}:${len}`,{type:0,len,n:one?len:0n});}
  const zero=uniform(0n),no=uniform(1n),yes=uniform(1n,true);
  function join(a,b){if(!a.len)return b;if(!b.len)return a;if(!a.n&&!b.n)return uniform(a.len+b.len);if(a.n===a.len&&b.n===b.len)return uniform(a.len+b.len,true);return mask(`c:${a.id}:${b.id}`,{type:1,a,b,len:a.len+b.len,n:a.n+b.n});}
  function rank(m,i){if(i<0n||i>=m.n)throw Error("rank bounds");if(!m.type)return i;return i<m.a.n?rank(m.a,i):m.a.len+rank(m.b,i-m.a.n);}
  function run(w,x){
    if(!w.n)return [x+w.add,empty,zero];
    const key=`${w.id}:${x}`;let r=memo.get(key);if(r){hits++;return r;}
    if(++work>limit)throw Error("transduction budget "+work);
    if(w.type===1){const z=x+w.k;if(z<0n)throw Error("invalid ordinary state");r=z%2n?[(z+9n)/2n,free((z+3n)/2n),no]:[z/2n+2n,carry(z/2n-2n),yes];}
    else{const [y,u,a]=run(w.a,x),[z,v,b]=run(w.b,y);r=[z,cat(u,v),join(a,b)];}
    memo.set(key,r);return r;
  }
  // Time is a separate persistent rank-select object. No absolute time enters
  // any transduction memo key.
  function schedule(type,len,n,args={}){scount++;return {type,len,n,...args};}
  function blank(len){return schedule(0,len,0n);}
  function unit(){return schedule(0,1n,1n);}
  function concatS(a,b){if(!a.len)return b;if(!b.len)return a;if(!a.n&&!b.n)return blank(a.len+b.len);return schedule(1,a.len+b.len,a.n+b.n,{a,b});}
  function filter(s,m){if(s.n!==m.len)throw Error("mask length mismatch");if(!m.n)return blank(s.len);if(m.n===m.len)return s;return schedule(2,s.len,m.n,{s,m});}
  function select(s,i){if(i<0n||i>=s.n)throw Error("select bounds");switch(s.type){case 0:return 0n;case 1:return i<s.a.n?select(s.a,i):s.a.len+select(s.b,i-s.a.n);case 2:return select(s.s,rank(s.m,i));case 3:return select(s.s,i+s.skip)-s.off;default:throw Error("unknown schedule");}}
  function suffixS(s,k,off){if(k===s.n)return blank(s.len-off);if(!k&&!off)return s;return schedule(3,s.len-off,s.n-k,{s,skip:k,off});}
  // Cut immediately after k carries. If k equals the number of carries
  // in a subtree, retain its trailing additions, not its whole subtree.
  function suffixW(w,k){
    if(!k)return w;
    if(k<0n||k>w.n)throw Error("word cut");
    if(w.type===1)return empty;
    if(w.type!==2)throw Error("cut free word");
    return k<=w.a.n?cat(suffixW(w.a,k),w.b):suffixW(w.b,k-w.a.n);
  }
  function word(w,s){if(w.n!==s.n)throw Error("word schedule mismatch");return {w,s};}
  const eps=word(empty,blank(0n));
  function concat(a,b){return word(cat(a.w,b.w),concatS(a.s,b.s));}
  function transduce(a,x){const [y,w,m]=run(a.w,x);return [y,word(w,filter(a.s,m))];}
  function lift(stream,x){
    let p;[x,p]=transduce(stream.p,x);
    if(!stream.q.w.n)return {p,q:word(empty,blank(stream.q.s.len))};
    const seen=new Map(),pieces=[];
    for(let i=0;i<10000;i++){
      if(seen.has(x)){
        const j=seen.get(x);let q=eps;
        for(let k=0;k<j;k++)p=concat(p,pieces[k]);
        for(let k=j;k<i;k++)q=concat(q,pieces[k]);
        onLevel({period:q.s.len,carries:q.w.n,cycle:i-j,prefix:p.s.len,work,nodes:serial,masks:mid,schedules:scount,hits});
        return {p,q};
      }
      seen.set(x,i);let a;[x,a]=transduce(stream.q,x);pieces.push(a);
    }
    throw Error("cycle budget");
  }
  function first(stream,x){
    const {p,q}=stream;
    if(p.w.n)return {dt:select(p.s,0n)+1n,Q:x+p.w.firstAdd+p.w.firstK+4n,part:0};
    if(q.w.n)return {dt:p.s.len+select(q.s,0n)+1n,Q:x+p.w.add+q.w.firstAdd+q.w.firstK+4n,part:1};
    return null;
  }
  function after(stream,f){
    const a=f.part?stream.q:stream.p;
    const off=select(a.s,0n)+1n;
    return {p:word(suffixW(a.w,1n),suffixS(a.s,1n,off)),q:stream.q};
  }
  function solve(n){
    let s=lift({p:eps,q:word(carry(2n),unit())},9n),x=10n,t=0n,m=2;
    for(let i=0;i<n;i++){
      const f=first(s,x);if(!f){onEvent({trap:true,t,m,work,nodes:serial,masks:mid,schedules:scount,hits});return;}
      t+=f.dt;let odd=f.Q,v=0;
      while(odd>0n&&odd%2n===0n){odd/=2n;v++;}
      onEvent({i:i+1,t,P:f.Q-2n,m,v,odd,hit:odd===1n,period:s.q.s.len,periodCarries:s.q.w.n,prefixCarries:s.p.w.n,work,nodes:serial,masks:mid,schedules:scount,hits});
      if(odd<=1n||i+1===n)return;
      s=after(s,f);let y=f.Q;for(let j=0;j<v;j++){y/=2n;s=lift(s,y);m++;}
      s=lift(s,(odd+5n)/2n);m++;x=(odd-1n)/2n;
    }
  }
  return {solve};
}
if(require.main===module){const stringify=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);rankGrammarG16({limit:Number(process.env.G16_NODE_LIMIT||500000),onEvent:r=>console.log(stringify(r))}).solve(Number(process.argv[2]||60));}
module.exports={rankGrammarG16};
