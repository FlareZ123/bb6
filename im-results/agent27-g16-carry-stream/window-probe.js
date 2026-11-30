"use strict";
// Probe each materialized input period's exact minimum map; not a root decision.
const {sparseG16}=require("./sparse.js");
function classify(w,x,cycle,depth){
  if(!w.ev.length)throw Error("requires a carrying input period");
  function g(y){for(const e of w.ev)y=(y+e.add+e.k+5n)/2n;return y+w.tail;}
  let m=2n,loops=0;
  for(;;){let z=g(m);if(z===m)break;if(z<m)throw Error("minimum iteration not monotone");m=z;if(++loops>1000)throw Error("minimum iteration limit");}
  const adjacent=g(m+1n)===m+1n;
  return {depth,inputPeriod:w.len.toString(),inputCarries:w.ev.length,minimum:m.toString(),adjacent,cycleStart:x.toString(),cycle,lowerWindow:x>=m&&x<=m+4n,upperTrap:adjacent&&x===m+5n,loops};
}
if(require.main===module){
  let depth=0;
  sparseG16({limit:5000000,onPeriod:(w,x,d)=>console.log(JSON.stringify(classify(w,x,d,++depth)))}).solve(35,()=>{});
}
module.exports={classify};
