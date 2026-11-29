"use strict";
// Standalone exact local-rewrite and finite regression checker. No dependencies.
function check(){
  const literal="1RB0RD_1RC0RA_0RD0RE_1LD1LB_1LA1LF_0LE---";
  const table=literal.replaceAll("_","").match(/.../g);
  const states="ABCDEF";
  function assert(x,msg){if(!x)throw Error(msg)}
  function finite(q,L,R,cost){
    const tape=new Map();
    [...L].forEach((b,i)=>tape.set(-1-i,b));
    [...R].forEach((b,i)=>tape.set(i,b));
    let h=0;
    const queries=[];
    for(let t=0;t<cost;t++){
      assert(tape.has(h),`read unspecified cell ${h} at ${t}`);
      const b=tape.get(h),op=table[2*states.indexOf(q)+Number(b)];
      assert(op!=="---",`hole at ${t}`);
      queries.push(q+b);
      tape.set(h,op[0]);h+=op[1]==="R"?1:-1;q=op[2];
    }
    return {q,h,tape,queries};
  }
  const basis=[
    ["A","","01",2,"A","01","",2],
    ["A","01","0000",15,"E","1","00101",-1],
    ["E","10","00101",22,"E","","0010111",-2],
    ["A","","11",4,"E","01","",2],
    ["E","01","1",2,"E","","101",-2],
    ["E","00","1",2,"E","","001",-2],
  ];
  for(const [q,L,R,cost,q1,L1,R1,d] of basis){
    const z=finite(q,L,R,cost),expected=new Map();
    [...L1].forEach((b,i)=>expected.set(d-1-i,b));
    [...R1].forEach((b,i)=>expected.set(d+i,b));
    assert(z.q===q1&&z.h===d,`state/head ${q} ${L} ${R}`);
    assert(z.tape.size===expected.size&&[...z.tape].every(([i,b])=>expected.get(i)===b),`tape ${q} ${L} ${R}`);
  }
  function exact(q,L,R,cost){
    const ones=new Set();
    [...L].forEach((b,i)=>{if(b==="1")ones.add(-i-1)});
    [...R].forEach((b,i)=>{if(b==="1")ones.add(i)});
    let h=0;
    const queries=[];
    for(let t=0;t<cost;t++){
      const b=Number(ones.has(h)),op=table[2*states.indexOf(q)+b];
      assert(op!=="---",`hole at ${t}`);
      if(cost===15)queries.push(q+b);
      if(op[0]==="1")ones.add(h);else ones.delete(h);
      h+=op[1]==="R"?1:-1;q=op[2];
    }
    let lo=h,hi=h;
    for(const p of ones){lo=Math.min(lo,p);hi=Math.max(hi,p)}
    return {q,L:Array.from({length:h-lo},(_,i)=>Number(ones.has(h-1-i))).join(""),R:Array.from({length:hi-h+1},(_,i)=>Number(ones.has(h+i))).join(""),h,queries};
  }
  const P=n=>"00"+"10".repeat(n)+"1";
  const first=exact("A","","",15);
  assert(first.q==="E"&&first.L===""&&first.R===P(1),"blank entry");
  for(let k=0;k<=30;k++){
    const n=3*k+1,u=2*k+2;
    const phase=exact("E","",P(n),24*n+64);
    assert(phase.q==="E"&&phase.L===""&&phase.R==="0010"+"1".repeat(2*n+5),`phase1 ${n}`);
    const z=exact("E","",phase.R,6*u*u+15*u);
    assert(z.q==="E"&&z.L===""&&z.R===P(2*n+5),`phase2 ${n}`);
  }
  return {literal,basis:basis.length,blankEntry:first,phaseInstances:31};
}
console.log(JSON.stringify(check(),null,2));
