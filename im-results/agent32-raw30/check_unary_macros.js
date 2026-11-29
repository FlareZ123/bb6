// Exact symbolic finite-macro checker for Raw30 unary growth families.
// No sampling: L and R are opaque arbitrary finite words. The checker
// rejects any trace that reads or removes a cell of either unknown tail.
// Nearest-first head-inclusive left zipper, nearest-first right zipper.
// The mathematical induction/return-cost derivations are in the two notes.
"use strict";
const assert = require("node:assert/strict");
const z=(q,l,r)=>({q,l:[...l],r:[...r]});
function run(table,n,start){
  const a=Array.from({length:12},(_,i)=>table.slice(3*i,3*i+3));
  assert.equal(table.length,36);
  let {q,l,r}=start;
  const head=(w)=>{const x=w[0]??"0";assert(/^[01]$/.test(x),"read of opaque tail "+x);return x};
  const tail=(w)=>{if(w.length)head(w);return w.slice(1)};
  for(let i=0;i<n;i++){
    const mv=a[2*(q.charCodeAt(0)-65)+Number(head(l))];
    assert.notEqual(mv,"---","unassigned transition used");
    const [w,d,t]=mv;
    if(d==="R"){l=[head(r),w,...tail(l)];r=tail(r)}
    else {r=[w,...r];l=tail(l)}
    q=t;
  }
  return {q,l,r};
}
let checks=0;
function eq(table,n,q,l,r,Q,L,R){
  assert.deepEqual(run(table,n,z(q,l,r)),z(Q,L,R),table+" at "+q+"("+l+","+r+")");
  checks++;
}
for(const [f,c,d,paired] of [["0RB",6,5,true],["0RC",4,3,true],["0RD",7,6,false],["1RD",5,4,false]]){
  const t="1RB---1RC0RD0RD1LB1LB0RE1LE0LF"+f+"0LA";
  eq(t,13,"A","","","A","","00111");
  eq(t,5,"A","","0011R","F","0011","0R");
  if(paired){
    eq(t,c,"F","0L","0111R","F","000L","01R");
    eq(t,d,"F","0L","01","E","0000L","");
  }else{
    eq(t,c,"F","0L","01R","F","00L","0R");
    eq(t,d,"F","0L","0","E","000L","");
  }
  eq(t,1,"E","0L","R","E","L","1R");
  eq(t,2,"E","11","R","A","","00R");
}
{
  const t="1RB---1RC1RD0RD1LB1LB0RE1LE0LF0LA0LB";
  eq(t,20,"A","","","A","","001111");
  eq(t,6,"A","","0011R","A","011","00R");
  eq(t,6,"A","0L","0011R","A","011L","00R");
  eq(t,11,"A","0L","00","F","11L","011");
  eq(t,8,"F","11L","0R","F","L","011R");
  eq(t,1,"F","","0R","A","","00R");
}
for(const v of ["0","1"]){
  const t="1RB---1RC1RD0RD1LB1LB0RE1LF1LC1LE"+v+"LA";
  eq(t,29,"A","","","A","",v+"11111");
  eq(t,v==="0"?5:3,"A","",v+"11R","E","1011","R");
  eq(t,3,"E","10L","1R","E","100L","R");
  eq(t,3,"E","10L","","E","000L","");
  eq(t,2,"E","00L","R","E","L","11R");
  eq(t,6,"E","11","R","E","101","R");
  eq(t,2,"E","01","R","A","",v+"1R");
}
console.log("accepted exact opaque-tail macros:",checks);
