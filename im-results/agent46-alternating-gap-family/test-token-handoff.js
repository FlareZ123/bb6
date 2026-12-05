"use strict";
const D=require("./mixed-dirty-clock.js"),N=require("./nested-odd.js"),T=require("./credit-trace.js"),step=require("./test-mixed-dirty-clock.js").step,A=require("./token-handoff.js");
let seed=1234567;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};let by={},tests=0;function check(f,G,r){let q=step(f,G);if(!D.eq(q.G,r.G)||q.cost!==r.cost||!D.eq(T.gatesOf(q),r.gates))throw Error(D.ser({f,G,q,r}));tests++;let key=q.G?N.classify(q.G):"halt";by[key]=(by[key]??0)+1;}
for(let j of [0n,1n,2n,3n,4n,5n,1000000000000000000001n])for(let a of [-1,0,1,2,3,4,5,8])for(let b of [-1,0,1,2,3,4,7])for(let k=0;k<8;k++){if(a===-1&&b!==-1)continue;let U=N.join([[1,j]],a<0?[]:[[a,1n]],b<0?[]:[[b,1n]],a<0||b<0?[]:Array.from({length:rnd(12)},()=>[rnd(9),1n]));let n=BigInt(rnd(12));check("1LC",N.join([[3,n]],D.lit("123"),U),A.transport123(n,U,step))}
const b0=tests;
for(let f of D.variants)for(let kind of ["2","00"])for(let j of [0n,1n,2n,3n,4n,5n,1000000000000000000000n,1000000000000000000001n])for(let k=0;k<100;k++){let U=N.join(Array.from({length:rnd(15)},()=>[rnd(9),1n])),n=BigInt(rnd(12)),y=BigInt(rnd(8)+(kind==="00"?1:0));check(f,N.join([[3,n],[2,1n],[1,j]],D.lit(kind),[[3,y]],U),A.common(f,kind,n,j,y,U,step))}
console.log(JSON.stringify({b0,common:tests-b0,by}));
