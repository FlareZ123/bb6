"use strict";
// Mass-only virgin cascade. No timestamps, raw signal DAG, or moving top.
// Every grouped input is >=5 until the first-six gate; see MassWordReduction.md.
const check=(p,m)=>{if(!p)throw Error(m)};
const json=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
function arena(cap=2_000_000,balanced=false){
  let nodes=0;const cache=new Map(),shiftCache=new Map();
  const nil={id:0,n:0n,sum:0n,h:0};
  function intern(key,make){
    const old=cache.get(key);if(old)return old;
    check(nodes<cap,"mass arena cap");
    const a={id:++nodes,...make()};cache.set(key,a);return a;
  }
  function leaf(u){
    u=BigInt(u);check(u>=5n,"invalid mass leaf "+u);
    return intern("l:"+u,()=>({n:1n,sum:u,h:1,u}));
  }
  function pair(a,b){
    if(!a.n)return b;if(!b.n)return a;
    return intern("c:"+a.id+":"+b.id,()=>({n:a.n+b.n,sum:a.sum+b.sum,h:1+Math.max(a.h,b.h),a,b}));
  }
  // AVL rope join is optional; the unbalanced variant preserves old DAG shapes.
  function rebalance(a,b){
    if(a.h>b.h+1){
      const x=a.a,y=a.b;
      if(x.h>=y.h)return pair(x,pair(y,b));
      return pair(pair(x,y.a),pair(y.b,b));
    }
    if(b.h>a.h+1){
      const x=b.a,y=b.b;
      if(y.h>=x.h)return pair(pair(a,x),y);
      return pair(pair(a,x.a),pair(x.b,y));
    }
    return pair(a,b);
  }
  function cat(a,b){
    if(!a.n)return b;if(!b.n)return a;
    if(!balanced)return pair(a,b);
    if(a.h>b.h+1)return rebalance(a.a,cat(a.b,b));
    if(b.h>a.h+1)return rebalance(cat(a,b.a),b.b);
    return pair(a,b);
  }
  function head(w){check(w.n>0n,"empty head");while(w.a)w=w.a;return w.u;}
  function dropFirst(w){
    check(w.n>0n,"empty drop");
    const rs=[];while(w.a){rs.push(w.b);w=w.a;}
    let v=nil;while(rs.length)v=cat(v,rs.pop());return v;
  }
  function shift(w,d){
    if(!d)return w;check(w.n>0n&&d>=0n,"invalid first mass shift");
    const key=w.id+":"+d,old=shiftCache.get(key);if(old)return old;
    const rs=[];let v=w;while(v.a){rs.push(v.b);v=v.a;}
    v=leaf(v.u+d);while(rs.length)v=pair(v,rs.pop());shiftCache.set(key,v);return v;
  }
  function word(g=nil,tail=0n){return {g,tail,mass:g.sum+tail};}
  function append(a,b){
    if(!b.g.n)return word(a.g,a.tail+b.tail);
    return word(cat(a.g,shift(b.g,a.tail)),b.tail);
  }
  function list(us){let a=us.map(leaf);if(!a.length)return nil;
    while(a.length>1){let b=[];for(let i=0;i<a.length;i+=2)b.push(i+1<a.length?cat(a[i],a[i+1]):a[i]);a=b;}return a[0];}
  function flatten(w,limit=100000){
    const xs=[],stack=[w];while(stack.length){let u=stack.pop();if(!u.n)continue;
      if(u.a)stack.push(u.b,u.a);else{check(xs.length<limit,"flatten cap");xs.push(u.u);}}
    return xs;
  }
  return {nil,leaf,cat,head,dropFirst,shift,word,append,list,flatten,nodes:()=>nodes};
}
function root(cap,balanced){
  const a=arena(cap,balanced);return {p:a.list([25n,18n,75n]),q:a.leaf(64n),a};
}
function lift(s,{cap=2_000_000,queryCap=4_000_000,balanced=false}={}){
  const a=arena(cap,balanced),memo=new Map();
  let requests=0,hits=0,steps=0;
  function get(w,x){
    if(!w.n)return {end:x,out:a.word()};
    const key=w.id+":"+x;
    const old=memo.get(key);if(old){hits++;return old;}
    const stack=[{w,x,key,stage:0}];
    function put(f,r){
      check(r.end+r.out.mass===f.x+f.w.sum,"flux mismatch");
      check(memo.size<queryCap,"mass query cap");memo.set(f.key,r);stack.pop();
    }
    function child(w,x){
      const key=w.id+":"+x;
      if(memo.has(key)){hits++;return memo.get(key);}
      stack.push({w,x,key,stage:0});return null;
    }
    while(stack.length){
      const f=stack.at(-1),w=f.w,x=f.x;
      if(f.stage===0){requests++;
        if(!w.a){
          const z=x+w.u,e=z%2n,y=(z-2n+5n*e)/2n,m=z-y;
          check(z>=5n&&y>=3n,"unsafe grouped update");
          steps++;
          put(f,{end:y,out:e===0n?a.word(a.leaf(m)):a.word(a.nil,m)});
          continue;
        }
        f.stage=1;
      }
      if(f.stage===1){
        const l=child(w.a,x);if(!l)continue;
        f.left=l;f.stage=2;
      }
      const r=child(w.b,f.left.end);if(!r)continue;
      put(f,{end:r.end,out:a.append(f.left.out,r.out)});
    }
    return memo.get(key);
  }
  const first=get(s.p,0n);
  let p=first.out,x=first.end,seen=new Map(),pieces=[];
  if(!s.q.n)return {p:p.g,q:a.nil,a,stats:{requests,hits,steps,queries:memo.size,periodBlocks:0}};
  // Nonempty input period has at least one group; boundary states
  // are bounded and the map modulo five has order 1,2,4,5.
  for(let i=0;i<10000;i++){
    if(seen.has(x)){
      const j=seen.get(x);
      for(let k=0;k<j;k++)p=a.append(p,pieces[k]);
      let q=a.word();
      for(let k=j;k<i;k++)q=a.append(q,pieces[k]);
      check(q.mass===BigInt(i-j)*s.q.sum,"period flux mismatch");
      let po=p.g,qo=a.nil;
      if(q.g.n){
        const h=a.head(q.g);
        if(p.tail===q.tail)qo=a.shift(q.g,q.tail);
        else{
          // Only the very first periodic output group differs; rotate
          // after it, instead of duplicating an entire cycle in the prefix.
          po=a.cat(po,a.leaf(h+p.tail));
          qo=a.cat(a.dropFirst(q.g),a.leaf(h+q.tail));
        }
      }
      return {p:po,q:qo,a,stats:{requests,hits,steps,queries:memo.size,periodBlocks:i-j,startupBlocks:j}};
    }
    seen.set(x,i);
    const r=get(s.q,x);x=r.end;pieces.push(r.out);
  }
  throw Error("mass period cap");
}
function first(s){return s.p.n?s.a.head(s.p):s.q.n?s.a.head(s.q):null;}
function solve(depth,{cap=2_000_000,queryCap=4_000_000,balanced=false,onRow=()=>{}}={}){
  let s=root(cap,balanced),previous=null,event=1;
  for(let d=0;d<=depth;d++){
    const h=first(s);
    if(h===null){onRow({depth:d,trap:true,event});return;}
    let q=h-2n,odd=q,v=0;
    while(odd>0n&&odd%2n===0n){odd/=2n;v++;}
    const newEvent=previous===null||previous%2n===1n;
    if(newEvent)event++;
    const row={depth:d,event,newEvent,head:h,Q:q,v,odd,hit:odd===1n,
      p:s.p.n,q:s.q.n,periodMass:s.q.sum,nodes:s.a.nodes(),
      height:Math.max(s.p.h,s.q.h),...s.stats};
    onRow(row);
    if(h===6n||d===depth)return;
    previous=h;
    try{s=lift(s,{cap,queryCap,balanced});}
    catch(e){if(!["mass arena cap","mass query cap"].includes(e.message))throw e;
      onRow({depth:d+1,limit:e.message,event});return;}
  }
}
module.exports={arena,root,lift,first,solve,json};
if(require.main===module){
  const depth=Number(process.argv[2]||120),cap=Number(process.argv[3]||2_000_000);
  solve(depth,{cap,queryCap:cap*3,balanced:process.argv[4]==="avl",onRow:r=>console.log(json(r))});
}
