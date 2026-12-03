function prove6272() {
  const T="1RB1RE_1RC1LB_0RD0LF_0RE1LE_1LC1RA_---0LB".replaceAll("_","").match(/.../g);
  const K=n=>[n,0,0], add=(x,y)=>x.map((v,i)=>v+y[i]), sub=(x,y)=>x.map((v,i)=>v-y[i]);
  const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const pos=x=>x[0]>0&&x.every(v=>v>=0);
  const zero=x=>x.every(v=>v===0);
  const a=[8,2,0],b=[8,0,1],p=[3,1,0];
  const assert=(x,msg)=>{if(!x)throw Error(msg)};
  function push(xs,bit,n=K(1)){
    assert(pos(n),"nonpositive push "+n);
    if(!xs.length&&bit===0)return;
    if(xs[0]?.[0]===bit)xs[0][1]=add(xs[0][1],n);else xs.unshift([bit,n]);
  }
  function pop(xs){
    if(!xs.length)return 0;
    const [bit,n]=xs[0], rem=sub(n,K(1));
    if(zero(rem))xs.shift();else {assert(pos(rem),"ambiguous pop "+rem);xs[0][1]=rem;}
    return bit;
  }
  function runs(parts){
    const xs=[];for(let i=parts.length-1;i>=0;i--){let [bit,n]=parts[i];push(xs,bit,typeof n==="number"?K(n):n)}return xs;
  }
  const C=(a,b)=>runs([[1,1],[0,2],[1,5],[0,1],[1,a],[0,2],[1,b],[0,1],[1,4]]);
  const L=C(a,b),R=runs([[0,2],[1,3]]);
  let q="A",v=0,h=K(0),time=K(0),checks=0;
  function one(tok){
    assert(tok===q+v,"query mismatch "+tok+" vs "+q+v);
    const z=T[2*"ABCDEF".indexOf(q)+v];assert(z!=="---","F0");
    const dir=z[1];push(dir==="R"?L:R,+z[0]);v=pop(dir==="R"?R:L);
    q=z[2];h=add(h,K(dir==="R"?1:-1));time=add(time,K(1));checks++;
  }
  function sweep(tok,n){
    const right=tok==="P",count=right?add(n,n):n;
    assert(v===1&&q===(right?"A":"B"),"sweep entry");
    assert(pos(count),"sweep length");
    const src=right?R:L,dst=right?L:R;push(src,1);
    const rem=sub(src[0][1],count);
    if(zero(rem))src.shift();else{assert(pos(rem),"sweep exceeds/ambiguous "+rem);src[0][1]=rem;}
    v=pop(src);push(dst,1,count);h=right?add(h,count):sub(h,count);time=add(time,count);checks++;
  }
  const U="B0 C1 F1 B0 C0 D0 E1", P="A0 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 F1";
  const blocks=[
    "A0 B0 C0 D1 E0 C1 F1 B1 B0 C1 F1 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 F1 S4 B0 C1 F1 Sa "+U,
    ...Array(3).fill("Pp A0 B0 C1 F1 Sa "+U),
    "Pp A0 B0 C0 D0 E1",
    "P1 A0 S5 "+U,
    "P3 "+P+" S7 "+U,
    "P2 A1 E0 C1 F1 S4 "+U,
    "P1 A0 B0 C1 F1 S4 "+U,
    "P1 A0 B0 C0 D1 E0 C1 F1 S3 "+U,
    "A1 E0 C1 F1 B0 C0 D0 E1",
    "A0 S3 "+U,
    "P2 "+P+" S5 "+U,
    "P1 A1 E0 C1 F1 S2 "+U,
    "A0 B0 C1 F1 S2 "+U
  ];
  const out=[];
  for(const block of blocks){const before=time;for(const tok of block.split(" ")){if(tok[0]==="P"||tok[0]==="S"){const n=tok.slice(1)==="a"?a:tok.slice(1)==="p"?p:K(+tok.slice(1));sweep(tok[0],n)}else one(tok)}out.push({q,v,h,dt:sub(time,before)})}
  assert(q==="A"&&v===0&&eq(L,C(add(a,K(6)),add(b,K(4))))&&eq(R,runs([[0,2],[1,3]])),"end tape");
  assert(eq(h,K(10))&&eq(time,add(K(246),a.map(x=>8*x))),"end clock");
  let tape=new Set(),head=0,state=0;
  for(let t=0;t<22391;t++){const z=T[2*state+Number(tape.has(head))];assert(z!=="---","hole in entry at "+t);if(z[0]==="1")tape.add(head);else tape.delete(head);head+=z[1]==="R"?1:-1;state="ABCDEF".indexOf(z[2]);}
  const expect=new Set(),l="100111110"+"1".repeat(38)+"00"+"1".repeat(42)+"01111";
  [...l].forEach((v,i)=>{if(v==="1")expect.add(63-i-1)});[..."000111"].forEach((v,i)=>{if(v==="1")expect.add(63+i)});
  assert(head===63&&state===0&&tape.size===expect.size&&[...tape].every(x=>expect.has(x)),"entry mismatch");
  return {checks,phases:out,time,head,entrySteps:22391,entryOnes:tape.size};
}
console.log(JSON.stringify(prove6272(),null,2));
