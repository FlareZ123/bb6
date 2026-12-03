// Exact finite kernels. An opaque-tail read throws; blank tails are explicit.
"use strict";
const assert = require("node:assert/strict");
const machine = "1RB0LC1RC0LD0RD0RE1LB0LA1RD0RF1RC---".match(/.../g);
const p="0111111", P="1101010", X="000101", J="100101010";
const U=k=>"1"+"01".repeat(k), S="110101";
function walk(q,L,R,steps,lb=false,rb=false) {
  for(let i=0;i<steps;i++){
    if(!R.length&&!rb) throw Error("opaque right at "+i);
    const b=+(R[0]||0), z=machine[2*q+b];
    if(z==="---") throw Error("missing transition at "+i);
    const w=z[0];
    if(z[1]==="R"){ L=w+L; R=R.slice(1); }
    else {
      if(!L.length&&!lb) throw Error("opaque left at "+i);
      R=(L[0]||"0")+w+R.slice(1); L=L.slice(1);
    }
    q=z.charCodeAt(2)-65;
  }
  return [q,L,R];
}
const kernels=[
  ["right",0,"",X+P,27,false,false,[0,p,X]],
  ["left",0,p,J,19,false,false,[0,"",J+P]],
  ["boundary",0,"",J,26,true,false,[0,"",X+P]],
  ["alt",0,p,X+"1010",51,false,false,[0,"",J+P+"1"]],
  ["short",0,p,X+S,93,false,true,[0,"",J+P+P+"1"]],
  ["end",0,p.repeat(3),X+"1",223,false,true,[0,"",J+U(14)]],
  ["seed",0,"","",1586,true,true,[0,"",X+P.repeat(5)+U(14)]],
];
for(const [name,q,l,r,n,lb,rb,want] of kernels){
  assert.deepEqual(walk(q,l,r,n,lb,rb),want,name);
  console.log(name,n,"exact");
}
// Independent regression tests only; the all-n proof uses opaque-tail kernels.
for(let n=1;n<=12;n++){
  const phases=[
    [n,U(14),n+2,U(9),46*n+58],
    [n+2,U(9),n+4,U(4),46*(n+2)+58],
    [n+4,U(4),n+5,S,46*(n+4)+58],
    [n+5,S,n+7,U(0),46*(n+5)+100],
    [n+7,U(0),n+5,U(14),46*(n+7)+192]
  ];
  for(const [a,u,b,v,c] of phases)
    assert.deepEqual(walk(0,"",X+P.repeat(a)+u,c,true,true),[0,"",X+P.repeat(b)+v]);
}
console.log("7 finite kernels and 60 phase regressions passed.");
