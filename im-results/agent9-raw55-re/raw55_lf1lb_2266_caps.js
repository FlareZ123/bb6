// Exact local cap checker for Raw55 LF1LB leaf 2266.
// Run with node; no dependencies. Unknown arbitrary tails are forbidden reads.
function verify() {
  const table="1RB0LA1RC1RA0RD0RB1LD0RE1RF1LF1LB---".match(/.../g);
  function run(q,L,R,n,blank=false) {
    const a=new Map();
    for(let i=0;i<L.length;i++)a.set(-1-i,+L[i]);
    for(let i=0;i<R.length;i++)a.set(i,+R[i]);
    let p=0;
    for(let t=0;t<n;t++){
      if(!blank&&!a.has(p))throw Error(`unknown tail read at ${t},${p}`);
      const z=table[2*q+(a.get(p)??0)];
      if(z==="---")throw Error(`F1 queried at ${t}`);
      a.set(p,+z[0]);p+=z[1]==="R"?1:-1;q=z.charCodeAt(2)-65;
    }
    let l="",r="";
    for(let i=p-1;a.has(i);i--)l+=a.get(i);
    for(let i=p;a.has(i);i++)r+=a.get(i);
    if(blank){
      const lo=Math.min(p,...a.keys()),hi=Math.max(p,...a.keys());
      l="";r="";
      for(let i=p-1;i>=lo;i--)l+=a.get(i)??0;
      for(let i=p;i<=hi;i++)r+=a.get(i)??0;
      l=l.replace(/0+$/,"");r=r.replace(/0+$/,"");
    }
    return [q,p,l,r];
  }
  const caps=[
    ["init",0,"","00000000000",10,0,0,"","10110000000"],
    ["leftEntry",0,"1110","1011",4,0,-4,"","00000011"],
    ["down",0,"1110","0000",14,0,-4,"","00000011"],
    ["bottom",0,"0","0000",20,0,4,"10111",""],
    ["up",0,"","0011",4,0,4,"1011",""],
    ["middle",0,"10","00110000000",36,4,0,"01","11001111000"],
    ["secondEntry",4,"011110","1",8,0,-6,"","0000001"],
    ["secondExit",0,"","00",2,2,2,"11",""],
    ["rightEntry",2,"","11001111000",37,0,11,"10111111110",""],
    ["evenCarry",0,"10","11000",31,0,5,"1011111",""],
    ["evenStop",0,"10","11110",22,0,2,"1111","111"],
    ["oddCarry",0,"10","00011",9,0,5,"1011110",""],
    ["oddStop",0,"10","0000",21,0,-1,"1","11111"],
    ["oddPop",0,"","0000",10,0,0,"","1011"]
  ];
  for(const [name,q,l,r,n,Q,p,L,R] of caps){
    if(JSON.stringify(run(q,l,r,n))!==JSON.stringify([Q,p,L,R]))throw Error(name);
  }
  if(JSON.stringify(run(0,"","",132,true))!==JSON.stringify([0,0,"111","000000000001111"]))throw Error("seed");
  // Diagnostic only: the universal proof is the word induction, not this loop.
  let T="1111", kind="E",total=132;
  for(let n=0;n<128;n++){
    let k=0,next,cost;
    if(kind==="E"){
      while(T.startsWith("11000",5*k))k++;
      const tail=T.slice(5*k);
      if(!tail.startsWith("1111"))throw Error("even grammar");
      next="00000".repeat(k)+"00011"+(tail.length===4?"":tail.slice(5));
      cost=172+36*n+36*k;
    }else{
      while(T.startsWith("00011",5*k))k++;
      const tail=T.slice(5*k);
      if(tail && !tail.startsWith("00000"))throw Error("odd grammar");
      next="11000".repeat(k)+"1111"+(tail?"0"+tail.slice(5):"");
      cost=168+36*n+24*k;
    }
    const got=run(0,"1110".repeat(n)+"111","0".repeat(11)+T,cost,true);
    const expected=[0,0,"1110".repeat(n+1)+"111","0".repeat(11)+next];
    if(JSON.stringify(got)!==JSON.stringify(expected))throw Error(`epoch ${n}: ${JSON.stringify(got)}`);
    T=next;kind=kind==="E"?"O":"E";total+=cost;
  }
  return {caps:caps.length,blankEntry:132,diagnosticEpochs:128,diagnosticPrimitiveSteps:total};
}
console.log(JSON.stringify(verify(),null,2));
