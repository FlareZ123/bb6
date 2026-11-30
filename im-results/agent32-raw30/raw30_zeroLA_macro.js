// Reproduce with node raw30_zeroLA_macro.js (no dependencies).
// Finite block-window inductive invariants plus a literal last-hole trace.
(function main(print) {
  const cases = [
    ["1RB0LE1RC0LA0RD1LB1LB0RF1RB0LB1RA---",6,1,3,3,208],
    ["1RB0LE1RC0LA0RD1LB1LB1RE1RF0LC0RA---",9,0,3,3,1797]
  ];
  const require = (ok,msg) => { if(!ok) throw Error(msg); };
  // Bits of a block are indexed from left to right, starting at bit 0.
  function macro(table,w,q,a) {
    const p=table.match(/.../g), seen=new Set, m=2**w;
    let h=q%w, state=Math.floor(q/w), word=a;
    while(h>=0&&h<w) {
      const id=(state*w+h)*m+word;
      if(seen.has(id)) return {loop:true};
      seen.add(id);
      const b=Math.floor(word/2**h)%2, tr=p[2*state+b];
      if(tr==="---") return null;
      word+=(Number(tr[0])-b)*2**h;
      state=tr.charCodeAt(2)-65; h+=tr[1]==="R"?1:-1;
    }
    return {a:word,right:h===w,q:state*w+(h===w?0:w-1)};
  }
  function certificate(table,w,offset,leftK,rightK) {
    const m=2**w, k=[leftK,rightK], edges=[new Map([[0,new Set([0])]]),new Map([[0,new Set([0])]])], configs=new Map, pending=[];
    const ids=[new Map([["",0]]),new Map([["",0]])], words=[[[]],[[]]], waiting=[new Map,new Map];
    const push=(side,s,b)=>{
      const a=words[side][s].concat(b).slice(-k[side]);
      while(a.length&&a[0]===0)a.shift();
      const key=a.join(",");
      if(!ids[side].has(key)){ids[side].set(key,words[side].length);words[side].push(a)}
      return ids[side].get(key);
    };
    function add(q,a,l,r){
      const key=[q,a,l,r].join(",");
      if(configs.has(key))return;
      const tr=macro(table,w,q,a);
      require(tr!==null,"reachable missing transition: "+key);
      require(configs.size<100000,"certificate resource limit");
      const c={q,a,l,r,tr};configs.set(key,c);pending.push(c);
    }
    function pop(c,e) {
      const b=e%m, s=Math.floor(e/m),tr=c.tr;
      if(tr.right)add(tr.q,b,push(0,c.l,tr.a),s);
      else add(tr.q,b,s,push(1,c.r,tr.a));
    }
    add(offset,0,0,0);
    for(let i=0;i<pending.length;i++){
      const c=pending[i],tr=c.tr;if(tr.loop)continue;
      const side=tr.right?1:0, destSide=1-side, old=tr.right?c.l:c.r;
      const dest=push(destSide,old,tr.a), e=m*old+tr.a;
      if(!edges[destSide].has(dest))edges[destSide].set(dest,new Set);
      const es=edges[destSide].get(dest);
      if(!es.has(e)){es.add(e);for(const d of waiting[destSide].get(dest)||[])pop(d,e)}
      const source=tr.right?c.r:c.l;
      if(!waiting[side].has(source))waiting[side].set(source,[]);
      waiting[side].get(source).push(c);
      for(const pe of edges[side].get(source)||[])pop(c,pe);
    }
    // Independently verify inductive closure, not merely the worklist's termination.
    const wordId=(side,s,b)=>{
      const a=words[side][s].concat(b).slice(-k[side]);
      while(a.length&&a[0]===0)a.shift();
      const id=ids[side].get(a.join(","));
      require(id!==undefined,"missing push state");return id;
    };
    require(configs.has([offset,0,0,0].join(",")),"missing initial config");
    for(let side=0;side<2;side++)require(edges[side].get(0)?.has(0),"missing blank pop");
    for(const c of configs.values()){
      const tr=macro(table,w,c.q,c.a);
      require(tr!==null,"invalid macro");
      if(tr.loop)continue;
      const side=tr.right?1:0, source=tr.right?c.r:c.l, old=tr.right?c.l:c.r, dest=wordId(1-side,old,tr.a);
      require(edges[1-side].get(dest)?.has(m*old+tr.a),"missing pushed edge");
      for(const e of edges[side].get(source)||[]){
        const b=e%m,s=Math.floor(e/m);
        const key=tr.right?[tr.q,b,dest,s]:[tr.q,b,s,dest];
        require(configs.has(key.join(",")),"missing successor");
      }
    }
    return {configurations:configs.size,stackStates:words.map(x=>x.length),edges:edges.map(x=>[...x.values()].reduce((s,e)=>s+e.size,0))};
  }
  for(const [table,w,offset,l,r,count] of cases){
    const result=certificate(table,w,offset,l,r);
    require(result.configurations===count,"unexpected invariant count");
    print({table,width:w,offset,leftK:l,rightK:r,...result});
  }
  const table="1RB1LE1RC0LA0RD1LB1LB1RF0RB0LE0RC---",p=table.match(/.../g),tape=new Set;
  let q=0,h=0,t=0;
  for(;t<=671;t++){
    const tr=p[2*q+Number(tape.has(h))];if(tr==="---")break;
    if(tr[0]==="1")tape.add(h);else tape.delete(h);
    h+=tr[1]==="R"?1:-1;q=tr.charCodeAt(2)-65;
  }
  require(t===671&&q===5&&tape.has(h),"incorrect halt trace");
  print({table,definedSteps:t,missingRow:"F1",head:h,ones:tape.size});
})(x=>console.log(JSON.stringify(x)));
