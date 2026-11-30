// Exact normalized source-window and macro-product certificate for the D122 trio.
// Run: node TrioNormalizedSourceCertificate.cjs
// Uses the existing untrusted DFA table; no language-search code or native oracle.
const fs = require('node:fs');
const path = require('node:path');
const source = fs.readFileSync(path.join(__dirname,'TrioRecursiveTransducerCertificate.cjs'),'utf8');
const d = JSON.parse(source.split('const d = ')[1].split(';\nfunction verify')[0]);
function verify(d){
  const names=["1RB0LF_1RC0RB_0RD0RF_0LD1RE_1LA---_1LA0LF","1RB0LF_1RC0RB_0RD0RF_0LD1RE_1LF---_1LA0LF","1RB0LE_1RC0RB_0RD0RE_0LD1RE_1LA1RF_0LA---"];
  const tables=names.map(t=>t.replaceAll("_","").match(/.../g));
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  assert(d.length===224&&d.every(r=>r.length===3&&r.every(x=>Number.isInteger(x)&&x>=-1&&x<d.length)),"DFA format");
  function move(v,m,q,x,read){
    const bit=read(x);assert(bit==="0"||bit==="1",`opaque read: ${q} ${x}`);
    const a=tables[v][2*"ABCDEF".indexOf(q)+Number(bit)];
    assert(a&&a!=="---",`hole read: ${q}${bit}`);
    m.set(x,a[0]);return [a[2],x+(a[1]==="R"?1:-1)];
  }
  // Each explicit window is flanked by arbitrary opaque tails. Head side
  // chooses whether the head is the first cell on the right or left ray.
  function primitive(v,a,b,n){
    const m=new Map;
    [...a.l].forEach((x,i)=>m.set(-1-i,x));[...a.r].forEach((x,i)=>m.set(i,x));
    let q=a.q,x=a.side==="L"?-1:0,cut=b.l.length-a.l.length;
    assert(a.l.length+a.r.length===b.l.length+b.r.length,"window size");
    for(let k=0;k<n;k++)[q,x]=move(v,m,q,x,i=>m.get(i));
    assert(q===b.q&&x===cut+(b.side==="L"?-1:0)&&[...b.l].every((c,i)=>m.get(cut-1-i)===c)&&[...b.r].every((c,i)=>m.get(cut+i)===c),"primitive mismatch "+JSON.stringify({v,a,b,n,q,x}));
  }
  const costs=[{a:8,b:14,c:16,z:4,frame:3},{a:8,b:14,c:16,z:4,frame:3},{a:10,b:18,c:18,z:6,frame:5}];
  function obligations(v){
    const f=v===2?"E":"F",c=(q,l,r,side="L")=>({q,l,r,side});
    return [
      ["base00",c("C","1","00","R"),c(f,"","010"),6],
      ["base010",c("C","1","010","R"),c(f,"","0101"),6],
      ["base110",c("C","1","110","R"),c(f,"","0100"),v===2?6:4],
      ["enter0",c("C","1","100","R"),c("C","1011","","R"),5],
      ["enter1",c("C","1","1010","R"),c("C","10011","","R"),6],
      ["enter2",c("C","1","10110","R"),c("C","100011","","R"),7],
      ["exit0",c(f,"011","0"),c(f,"","0010"),v===2?5:3],
      ["reenter1",c(f,"0011","0"),c("C","10111","","R"),4],
      ["reenter2",c(f,"00011","0"),c("C","101011","","R"),4],
      ["exit1",c(f,"0111","0"),c(f,"","00010"),v===2?8:4],
      ["exit2",c(f,"01011","0"),c(f,"","001010"),v===2?7:5],
      ["rootEnter",c("A","0","10"),c("C","101","","R"),3],
      ["frameEnter",c("C","","100","R"),c("C","101","","R"),5],
      ["frameExit0",c(f,"01","0"),c(f,"","010"),2],
      ["frameExit",c(f,"101","0"),c(f,"","0100"),v===2?5:3],
      ["rootExit",c(f,"0",""),c("A","","1"),1]
    ];
  }
  let primitiveCount=0;
  for(let v=0;v<3;v++){
    const ob=obligations(v);for(const [name,a,b,n] of ob){primitive(v,a,b,n);primitiveCount++}
    const m=Object.fromEntries(ob.map(([name,a,b,n])=>[name,n])),c=costs[v];
    assert(c.a===m.enter0+m.exit0&&c.b===m.enter1+m.reenter1+m.exit1&&c.c===m.enter2+m.reenter2+m.exit2&&c.z===m.base110&&c.frame===m.frameExit,"cost derivation");
  }
  function rules(v){
    const {a,b,c,z}=costs[v];
    // [input prefix, output prefix, next evaluator, primitive cost].
    // U = raise the first output digit of H, not a different machine call.
    const R={
      H:[["00","1","D",6],["010","11","D",6],["011","12","D",6],["2","10","D",z],["10","01","H",a],["11","001","K",b],["12","011","K",c]],
      K:[["000","01","H",6+a],["001","001","K",6+b],["002","011","K",6+c],["010","001","K",6+b],["011","011","K",6+c],["2","01","H",z+a],["10","1","U",a+6],["11","11","K",b+6],["12","12","K",c+6]],
      G:[["1","01","H",z+a],["00","1","U",a+6],["01","11","K",b+6],["02","12","K",c+6]],
      D:[["0","0","D",0],["1","1","D",0],["2","2","D",0]]
    };
    R.U=R.H.map(([i,o,q,t])=>[i,String(Number(o[0])+1)+o.slice(1),q,t]);
    return R;
  }
  function walk(a,w){for(const c of w){a=d[a][Number(c)];if(a<0)return -1}return a}
  const R=rules(0),Q=[[0,0,"G"]],seen=new Set(["0,0,G"]);let edges=0,covered=0;
  for(const [a,b,q] of Q){
    for(let i=0;i<27;i++){
      const w=i.toString(3).padStart(3,"0");if(walk(a,w)<0)continue;
      assert(R[q].filter(([u])=>w.startsWith(u)).length===1,"incomplete macro partition "+[a,b,q,w]);covered++;
    }
    for(const [i,o,p] of R[q]){
      const aa=walk(a,i);if(aa<0)continue;
      const bb=walk(b,o);assert(bb>=0,"output rejected "+[a,b,q,i,o]);
      const t=[aa,bb,p],key=t.join(",");edges++;if(!seen.has(key)){Q.push(t);seen.add(key)}
    }
  }
  const zeroSafe=[];for(let a=0;a<d.length;a++){
    let s=new Set,b=a;while(b>=0&&!s.has(b)){s.add(b);b=d[b][0]}if(b>=0)zeroSafe.push(a)
  }
  assert(zeroSafe.includes(0),"blank seed rejected");let tailMax=0;
  for(let [a,b,q] of Q){
    if(!zeroSafe.includes(a))continue;
    let n=0;while(q!=="D"){
      const row=R[q].find(([i])=>/^0+$/.test(i));assert(row,"zero-tail macro missing");
      const [i,o,p]=row;a=walk(a,i);b=walk(b,o);q=p;n+=i.length;
      assert(a>=0&&b>=0&&seen.has([a,b,q].join(","))&&n<=5,"zero-tail termination");
    }
    assert(zeroSafe.includes(b),"copy-state output zero tail");tailMax=Math.max(tailMax,n);
  }
  function scan(v,q,w){
    const R=rules(v);let o="",cost=0,k=0;
    while(q!=="D"){
      const look=(w.slice(k)+"000").slice(0,3);
      const row=R[q].find(([i])=>look.startsWith(i));assert(row,"undefined scanner "+q+" "+look);
      const [i,p,s,t]=row;k+=i.length;o+=p;q=s;cost+=t;
      assert(k<=w.length+5,"active scan exceeds zero-tail budget");
    }
    return {out:(o+w.slice(k)).replace(/0+$/,""),cost};
  }
  const enc=w=>[...w].map(c=>"1".repeat(Number(c))+"0").join("");
  // Independent primitive replay regression for exact weighted root return.
  // Not used to infer the unbounded closure theorem.
  const replay=[];
  for(let v=0;v<3;v++){
    const m=new Map;let q="A",x=0,steps=0,w="",p=0;
    const advance=n=>{for(let i=0;i<n;i++){[q,x]=move(v,m,q,x,j=>m.get(j)??"0");steps++}};
    function root(){
      const expected="10"+"100".repeat(p)+"010"+enc(w);
      assert(q==="A"&&(m.get(x)??"0")==="0","root state");
      const ones=new Set([...expected].flatMap((b,i)=>b==="1"?[x+i+1]:[]));
      for(const [j,b] of m)if(b==="1")assert(ones.delete(j),"extra root 1");
      assert(ones.size===0,"missing root 1");
    }
    advance(v===2?12:10);root();const c=costs[v];
    for(;p<64;){
      const z=scan(v,"G",w),t=18+c.b+2*(5+c.frame)*p+z.cost;
      assert(Number.isSafeInteger(t)&&t>0,"epoch cost");
      advance(t);w=z.out;p++;root();
      const a=walk(0,w);assert(a>=0&&zeroSafe.includes(a),"finite root word rejected");
    }
    replay.push({variant:v,epochs:p,primitiveSteps:steps,tokenLength:w.length});
  }
  return {primitiveWindows:primitiveCount,dfaStates:d.length,macroProductStates:Q.length,macroEdges:edges,acceptedLookaheads:covered,zeroSafe,zeroTailMax:tailMax,replay};
}
console.log(JSON.stringify(verify(d),null,2));
