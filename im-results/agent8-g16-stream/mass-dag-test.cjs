"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const {root,lift,solve,json}=require("./mass-dag.cjs");
function direct(us){
  let x=0n,b=0n,out=[];
  for(const u of us){
    const e=(x+u)%2n,y=(x+u-2n+5n*e)/2n;
    b+=x+u-y;x=y;
    if(!e){out.push(b);b=0n;}
  }
  return out;
}
function take(s,n){
  const out=[];
  function walk(w){
    let st=[w];while(st.length&&out.length<n){
      const a=st.pop();if(!a.n)continue;
      if(a.a)st.push(a.b,a.a);else out.push(a.u);
    }
  }
  walk(s.p);while(s.q.n&&out.length<n)walk(s.q);
  return out;
}
for(const balanced of [false,true]){
  let s=root(500000,balanced),u=[25n,18n,75n,...Array(32768).fill(64n)];
  for(let d=0;d<12;d++){
    assert.deepEqual(take(s,u.length),u,"depth "+d+" balanced "+balanced);
    u=direct(u);s=lift(s,{cap:500000,balanced});
  }
}
const expected=JSON.parse(fs.readFileSync(require("node:path").join(__dirname,"../agent27-g16-carry-stream/native-run-46328114913.json"))).rows.filter(r=>r.type==="event");
const cap=Number(process.argv[2]||500000),balanced=process.argv[3]==="avl";
let compared=0,rows=[];
const start=Date.now();
solve(160,{cap,queryCap:cap*3,balanced,onRow:r=>{
  rows.push(r);
  if(r.newEvent&&r.event<=expected.length){
    const x=expected[r.event-1];
    assert.equal(r.Q.toString(),(BigInt(x.P)+2n).toString(),"Q event "+r.event);
    assert.equal(r.odd.toString(),x.odd,"odd event "+r.event);
    assert.equal(r.v,x.v,"valuation event "+r.event);
    compared++;
  }
  console.log(json(r));
}});
assert(compared>=10);
console.log("summary",json({compared,balanced,cap,elapsed:Date.now()-start,last:rows.at(-1),lastEvent:rows.filter(r=>r.newEvent).at(-1)}));
