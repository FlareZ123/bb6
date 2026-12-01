// Exact compressed frontier evaluator for F421. Node.js, BigInt only.
function createEngine() {
  const z = { id: 0, tag: "empty", len: 0n, last: -1n };
  const b0 = { id: 1, tag: "bit", bit: "0", len: 1n, last: -1n };
  const b1 = { id: 2, tag: "bit", bit: "1", len: 1n, last: 0n };
  let next = 3;
  const intern = new Map();
  function node(key, val) {
    let n = intern.get(key);
    if (!n) { n = { id: next++, ...val }; intern.set(key, n); }
    return n;
  }
  function rep(x,n) {
    if (typeof n !== "bigint" || n < 0n) throw Error("bad repetition");
    if (n === 0n || x === z) return z;
    if (n === 1n) return x;
    if (x.tag === "rep") return rep(x.x,x.n*n);
    return node(`r${x.id}:${n}`, {tag:"rep", x,n,len:x.len*n,last:x.last<0n?-1n:x.len*(n-1n)+x.last});
  }
  function cat(x,y) {
    if (x === z) return y;
    if (y === z) return x;
    let a=x.tag==="rep"?x.x:x, b=y.tag==="rep"?y.x:y;
    if(a===b)return rep(a,(x.tag==="rep"?x.n:1n)+(y.tag==="rep"?y.n:1n));
    return node(`c${x.id}:${y.id}`, {tag:"cat",x,y,len:x.len+y.len,last:y.last<0n?x.last:x.len+y.last});
  }
  function join(xs) {
    xs=xs.filter(x=>x!==z);
    function go(a,b){if(a===b)return z;if(a+1===b)return xs[a];let m=Math.floor((a+b)/2);return cat(go(a,m),go(m,b));}
    return go(0,xs.length);
  }
  function bits(s) {
    return join([...s].map(b=>{if(b==="0")return b0;if(b==="1")return b1;throw Error("bad bit");}));
  }
  function parts(xs){return join(xs.map(([s,n])=>rep(bits(s),n)));}
  function slice(x,i,n){
    if(i<0n||n<0n||i+n>x.len)throw Error("bad slice");
    if(n===0n)return z;if(i===0n&&n===x.len)return x;
    if(x.tag==="cat"){
      if(i>=x.x.len)return slice(x.y,i-x.x.len,n);
      let k=x.x.len-i;if(k>=n)return slice(x.x,i,n);
      return cat(slice(x.x,i,k),slice(x.y,0n,n-k));
    }
    if(x.tag==="rep"){
      let u=x.x,k=i%u.len,ans=[];
      if(k!==0n){let m=u.len-k;if(m>n)m=n;ans.push(slice(u,k,m));n-=m;}
      ans.push(rep(u,n/u.len));let t=n%u.len;if(t)ans.push(slice(u,0n,t));return join(ans);
    }
    throw Error("unexpected slice");
  }
  function trim(x){return slice(x,0n,x.last+1n);}
  function string(x,cap=1000000n){
    if(x.len>cap)throw Error("materialization cap");
    if(x.tag==="empty")return "";
    if(x.tag==="bit")return x.bit;
    if(x.tag==="cat")return string(x.x,cap)+string(x.y,cap);
    return string(x.x,cap).repeat(Number(x.n));
  }
  // Delta returns {state, out: a word node, stop: null or terminal label, charge}.
  function apply(root,initial,delta){
    const memo=new Map();let calls=0;
    function run(x,s){
      const key=x.id+"|"+s;let old=memo.get(key);if(old)return old;calls++;
      let r;
      if(x===z)r={state:s,out:z,rest:z,stop:null,used:0n,charge:0n};
      else if(x.tag==="bit")r={...delta(s,x.bit),rest:z,used:1n};
      else if(x.tag==="cat"){
        let a=run(x.x,s);
        if(a.stop)r={...a,rest:cat(a.rest,x.y)};
        else{
          let b=run(x.y,a.state);
          r={...b,out:cat(a.out,b.out),used:a.used+b.used,charge:a.charge+b.charge};
        }
      } else {
        let i=0n,state=s,used=0n,charge=0n,history=[],seen=new Map(),outputs=[],stopped=false;
        while(i<x.n){
          if(seen!==null){
            if(seen.has(state)){
              const cy=history.slice(seen.get(state)),w=BigInt(cy.length),k=(x.n-i)/w;
              if(k){
                outputs.push(rep(join(cy.map(t=>t.out)),k));
                used+=k*cy.reduce((a,t)=>a+t.used,0n);
                charge+=k*cy.reduce((a,t)=>a+t.charge,0n);
                i+=k*w;
              }
              seen=null;
              if(i===x.n)break;
            }else seen.set(state,history.length);
          }
          let a=run(x.x,state);outputs.push(a.out);used+=a.used;charge+=a.charge;
          if(a.stop){r={...a,out:join(outputs),rest:cat(a.rest,rep(x.x,x.n-i-1n)),used,charge};stopped=true;break;}
          history.push(a);state=a.state;i++;
        }
        if(!stopped)r={state,out:join(outputs),rest:z,stop:null,used,charge};
      }
      memo.set(key,r);return r;
    }
    return {...run(root,initial),calls};
  }
  const continueMap={"10":"01","110":"011","010":"101"};
  const terminal={"00":"d","011":"e","111":"bad"};
  function parseDelta(s,b){
    s+=b;
    if(continueMap[s])return {state:"",out:bits(continueMap[s]),stop:null,charge:0n};
    if(terminal[s])return {state:"",out:z,stop:terminal[s],charge:0n};
    if(!["0","1","01","11"].includes(s))throw Error("parser prefix");
    return {state:s,out:z,stop:null,charge:0n};
  }
  function pairDelta(s,b){
    let [last,pending]=s.split("|");
    if(!pending)return {state:last+"|"+b,out:z,stop:null,charge:0n};
    let p=pending+b;
    if(p==="00")throw Error("00 in rightward stream");
    return {state:p+"|",out:last?bits(last==="11"?"00":last):z,stop:null,charge:p==="01"?1n:0n};
  }
  function frontier(x){
    const p=apply(cat(x,bits("000")),"",parseDelta);
    if(!p.stop)throw Error("missing terminal");
    if(p.stop==="bad")return {bad:true,cost:p.used-1n,used:p.used,work:p.calls};
    const odd=p.used%2n===1n, stream=join([odd?z:b1,p.out,bits(p.stop==="d"?"1":"10")]);
    if(stream.len!==p.used-(odd?1n:0n))throw Error("length identity");
    const q=apply(stream,"|",pairDelta);
    if(q.state!==(p.stop==="d"?"11|":"10|"))throw Error("terminal pair");
    const word=trim(join([bits(odd?"00":"10"),q.out,bits(p.stop==="d"?"01":"10"),p.rest]));
    return {bad:false,word,cost:p.used+2n*(p.used/2n)+4n*q.charge+2n,used:p.used,odd,kind:p.stop,shift:odd?1n:2n,work:p.calls+q.calls};
  }
  function principal(x){
    const a=frontier(x);if(a.bad||!a.odd)return a;
    const b=frontier(a.word);if(b.bad)throw Error("odd return's immediate bounce queried F1");
    return {...b,kind:a.kind,odd:true,cost:a.cost+b.cost,shift:a.shift+b.shift,work:a.work+b.work};
  }
  function equalParts(x,ps){
    const total=ps.reduce((a,[s,n])=>a+BigInt(s.length)*n,0n);
    if(total!==x.len)return false;let i=0n;
    for(const [s,n] of ps){
      if(n===0n)continue;
      let len=BigInt(s.length)*n;
      const r=apply(slice(x,i,len),"0",(state,b)=>{
        let j=Number(state);
        return {state:String((j+1)%s.length),out:z,stop:b===s[j]?null:"mismatch",charge:0n};
      });
      if(r.stop||r.state!=="0")return false;i+=len;
    }
    return true;
  }
  function reachable(x){
    const ids=new Set(),stack=[x];while(stack.length){let q=stack.pop();if(ids.has(q.id))continue;ids.add(q.id);if(q.x)stack.push(q.x);if(q.y)stack.push(q.y);}
    return ids.size;
  }
  return {z,bits,rep,cat,join,parts,slice,trim,string,apply,frontier,principal,equalParts,reachable,allocated:()=>next};
}

function selftest(){
  const E=createEngine(),tr=[[[1,1,1],[0,-1,2]],[[1,1,2],[0,1,2]],[[1,-1,3],[0,1,1]],[[1,-1,0],[0,-1,4]],[[1,-1,3],[1,-1,5]],[[1,-1,3],null]];
  function check(input,r){
    let ones=new Set([1]),head=0,state=3;
    for(let i=0;i<input.length;i++)if(input[i]==="1")ones.add(-i);
    for(let i=0n;i<r.cost;i++){
      let t=tr[state][ones.has(head)?1:0];if(!t)throw Error("early F1");
      if(t[0])ones.add(head);else ones.delete(head);head+=t[1];state=t[2];
    }
    if(r.bad){if(state!==5||!ones.has(head))throw Error("not F1");return;}
    let out=E.string(r.word),expected=new Set([head+1]);for(let i=0;i<out.length;i++)if(out[i]==="1")expected.add(head-i);
    if(state!==3||head!==Number(r.shift)||ones.size!==expected.size||[...ones].some(i=>!expected.has(i)))throw Error("literal mismatch "+input+" -> "+out);
  }
  let seed=0xF4213AC1;
  function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
  let bad=0,odd=0,ok=0,maxCost=0n;
  // Random arbitrary compressed words, not just previously guarded rows.
  for(let i=0;i<2400;i++){
    let xs=Array.from({length:1+rnd(7)},()=>[Array.from({length:1+rnd(6)},()=>String(rnd(2))).join(""),BigInt(1+rnd(8))]);
    let x=E.parts(xs),r=E.frontier(x);check(E.string(x),r);
    if(r.bad)bad++;else{ok++;if(r.odd){odd++;let p=E.principal(x);check(E.string(x),p);}}
    if(r.cost>maxCost)maxCost=r.cost;
  }
  // Independent small blank orbit: the literal frontier 11 is reached at t=3.
  let x=E.bits("11"),cost=3n,pos=0n;
  for(let i=0;i<1000;i++){
    let r=E.frontier(x);if(r.bad)throw Error("actual F1");check(E.string(x),r);x=r.word;cost+=r.cost;pos+=r.shift;
  }
  // Exact huge all-clear barrier crossing; fully compare output to periodic segments.
  const a=2n**8215n+31n,b=2n**8192n+7n,c=2n**8000n+19n;
  const huge=E.parts([["10",a],["01",b],["00",1n],["01",c]]),r=E.principal(huge);
  if(r.bad||r.cost!==8n*a+4n*b+13n||!E.equalParts(r.word,[["10",1n],["01",a+1n],["10",b],["011",1n],["01",c-1n]]))throw Error("huge barrier mismatch");
  return {random:2400,bad,odd,ok,maxCost:String(maxCost),blankReturns:1000,blankClock:String(cost),blankRelativeHead:String(pos),hugeInputBits:huge.len.toString(2).length,hugeOutputNodes:E.reachable(r.word),hugeTransducerWork:r.work};
}
if(typeof module!=='undefined')module.exports={createEngine,selftest};
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(selftest()));
