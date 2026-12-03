// Exact finite checks for the shared home-return language; discovery is separate.
const assert=require("assert"),{far}=require("./learn_far.js"),hits=require("./home_map_hits.json");
const D=[1,1,2,3,4,5,6,4,1,7,7,1,1,8,7,7,3,9,6,7],F=[true,true,true,true,true,false,true,false,true,true];
function go(q,w){for(let b of w)q=D[2*q+Number(b)];return q}
for(let q=0;q<10;q++)assert.strictEqual(F[q],F[go(q,"0")]);
assert(F[go(0,"11")]);assert.strictEqual(go(7,"0"),7);assert.strictEqual(go(7,"1"),7);
const pairs=[[0,0],[5,4],[8,1]],keys=new Set(pairs.map(x=>x.join(",")));
for(let [i,o] of pairs){
  assert.strictEqual(go(i,"1111"),7);
  for(let x of ["101","1101"]){let a=go(i,x),b=go(o,"0".repeat(x.length));assert(a===7||keys.has(a+","+b))}
  for(let [x,y] of [["0","1"],["100","011"],["1100","0011"],["1110","0011"]])assert.strictEqual(go(i,x),go(o,y));
}
for(let [id,v] of Object.entries(hits)){assert.strictEqual(v.dfa[0],0);assert.strictEqual(v.dfa.length,2*v.size);assert(far(v.table,v.reverse,v.dfa));console.log("exact FAR",id,v.size)}
console.log("shared inductive home language: checked");

const Dz=[1,1,2,3,4,5,4,4,6,7,7,6,8,0,7,7,1,7],Fz=[true,true,true,true,true,false,true,false,true];
function gz(q,w){for(let b of w)q=Dz[2*q+Number(b)];return q}
for(let q=0;q<9;q++)assert.strictEqual(Fz[q],Fz[gz(q,"0")]);
assert(Fz[gz(0,"1")]);assert.strictEqual(gz(7,"0"),7);assert.strictEqual(gz(7,"1"),7);
const pz=[[0,0],[2,3],[4,5]],kz=new Set(pz.map(x=>x.join(",")));
for(let [i,o] of pz){
  assert.strictEqual(gz(i,"1101"),7);
  for(let [x,y] of [["10","01"],["111","001"]]){let a=gz(i,x),b=gz(o,y);assert(a===7||kz.has(a+","+b))}
  for(let [x,y] of [["0","1"],["1100","0011"]])assert.strictEqual(gz(i,x),gz(o,y));
}
console.log("0RC normalized inductive home language: checked");
