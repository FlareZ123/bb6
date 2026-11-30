'use strict';
const assert=require('node:assert/strict');
const T=[8,22,11,2,17,13,11,8,4,25,14,2];
const rules=[
  [
    "entry",
    0,
    "0#",
    "",
    2,
    2,
    "1#",
    "1"
  ],
  [
    "leftP",
    2,
    "101#",
    "$",
    2,
    2,
    "1#",
    "10$"
  ],
  [
    "leftU",
    2,
    "10111#",
    "$",
    8,
    2,
    "1#",
    "1110$"
  ],
  [
    "zeroTurn",
    2,
    "10001#",
    "$",
    6,
    0,
    "00111#",
    "$"
  ],
  [
    "rightZ",
    0,
    "0#",
    "1110$",
    4,
    0,
    "00001#",
    "$"
  ],
  [
    "rightP",
    0,
    "0#",
    "10$",
    2,
    0,
    "001#",
    "$"
  ],
  [
    "rightEnd",
    0,
    "0#",
    "1",
    2,
    0,
    "001#",
    ""
  ],
  [
    "overflowStart",
    2,
    "1011",
    "$",
    13,
    0,
    "101011",
    "0$"
  ],
  [
    "overflowZ",
    0,
    "101#",
    "01110$",
    4,
    0,
    "1010001#",
    "0$"
  ],
  [
    "overflowPair",
    0,
    "101#",
    "01010$",
    12,
    0,
    "1010111#",
    "0$"
  ],
  [
    "overflowEvenEnd",
    0,
    "101#",
    "01",
    12,
    0,
    "0010111#",
    ""
  ],
  [
    "overflowOddEnd",
    0,
    "101#",
    "0101",
    19,
    0,
    "0011010111#",
    ""
  ],
  [
    "markedStart",
    0,
    "001101#",
    "",
    9,
    2,
    "1#",
    "101101"
  ],
  [
    "markedFinish",
    0,
    "0#",
    "101101",
    16,
    0,
    "001011101#",
    ""
  ],
  [
    "markerCreate",
    0,
    "101#",
    "0101110$",
    14,
    0,
    "100010111#",
    "0$"
  ],
  [
    "markerPair",
    0,
    "100010111#",
    "01010$",
    12,
    0,
    "1010110010111#",
    "0$"
  ],
  [
    "markerHit",
    2,
    "1011001#",
    "$",
    8,
    4,
    "1#",
    "010110$"
  ]
];
function run(q,l,r,n) {
  for(let i=0;i<n;i++){
    const b=l[0]??"0";
    assert(b==="0"||b==="1","opaque tail read");
    const c=T[2*q+Number(b)];
    if(c===25)return {hit:i,q,l,r};
    const z=c-1,w=z%4>=2?"1":"0";
    if(z%2){l=(r[0]??"0")+w+l.slice(1);r=r.slice(1)}
    else {r=w+r;l=l.slice(1)}
    q=z>>2;
  }
  return {q,l,r,hit:T[2*q+Number(l[0]??"0")]===25?n:null};
}
for(const [name,q,l,r,n,Q,L,R] of rules){
  const got=run(q,l,r,n);
  assert.deepEqual([got.q,got.l,got.r],[Q,L,R],name);
  assert(got.hit===null||got.hit===n);
}
const seed=run(0,"","",96);
assert.deepEqual([seed.q,seed.l,seed.r],[0,"001000101110001011",""]);
const Z="0001",U="0111",P="01",S="011";
let count=0;
for(let j=3;j<=21;j+=2)for(let a=1;a<=9;a++){
  const n=8*j+12*(1+a)+40+4*j+13;
  const got=run(0,"0"+P.repeat(j)+U+P+U.repeat(a)+S,"",n);
  assert.equal(got.hit,n);assert.equal(got.q,4);assert.equal(got.l[0],"1");
  count++;
}
const d=2n**65n-2n**58n-2n,t=2n*d*d+38n*d+29913n;
assert.equal(t,2679889793001863515356345742545731482773n);
console.log({symbolicRules:rules.length,seed:96,syntheticMarkedOverflowChecks:count,firstHole:t.toString(),halt:(t+1n).toString()});
