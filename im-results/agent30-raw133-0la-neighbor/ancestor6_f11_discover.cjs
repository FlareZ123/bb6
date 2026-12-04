/* Fast discovery for the exact F1=0RF sibling. Keep recipe and residual
   literal roster, not just aggregate counts. No theorem is claimed here. */
const fs=require("node:fs"),path=require("node:path"),d=require("./discover.cjs"),e=require("./ancestor5.cjs");
const opts={root:"1RB0LF1RC---0RD---1LE---0LA------0RF",target:"not-a-target",
  slot:10,query:7,fastOnly:true,noCert:true,extraSpecCount:0,limit:12000,fallback:20000};
function run(x,dir){
  const b=e.buildBranch(d,x,opts);
  const rec={x:b.x,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,recipe:b.recipe,residual:b.residual};
  fs.mkdirSync(dir,{recursive:true});
  fs.writeFileSync(path.join(dir,String(x).padStart(2,"0")+".json"),JSON.stringify(rec,null,2)+"\n");
  console.log("F11_DISCOVERY",JSON.stringify({x:b.x,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,residual:b.residual}));
}
if(require.main===module)run(Number(process.argv[2]),process.argv[3]);
module.exports={run,opts};
