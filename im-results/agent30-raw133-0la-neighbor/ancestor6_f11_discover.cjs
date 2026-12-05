/* Fast discovery for exact F1=0RF and F1=1RF siblings. Keep recipe and residual
   literal roster, not just aggregate counts. No theorem is claimed here. */
const fs=require("node:fs"),path=require("node:path"),d=require("./discover.cjs"),e=require("./ancestor5.cjs");
const opts={root:"1RB0LF1RC---0RD---1LE---0LA------0RF",target:"not-a-target",
  slot:10,query:7,fastOnly:true,noCert:true,extraSpecCount:0,limit:12000,fallback:20000};
function run(x,dir,family="f11"){
  if(!["f11","f23"].includes(family))throw Error("unsupported family "+family);
  if(!Number.isInteger(x)||x<0||x>=24)throw Error("invalid ordinary move index "+x);
  const selected=family==="f11"?opts:{...opts,root:"1RB0LF1RC---0RD---1LE---0LA------1RF"};
  const b=e.buildBranch(d,x,selected);
  const rec={x:b.x,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,recipe:b.recipe,residual:b.residual};
  fs.mkdirSync(dir,{recursive:true});
  fs.writeFileSync(path.join(dir,String(x).padStart(2,"0")+".json"),JSON.stringify(rec,null,2)+"\n");
  console.log(family.toUpperCase()+"_DISCOVERY",JSON.stringify({x:b.x,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,residual:b.residual}));
}
if(require.main===module)run(Number(process.argv[2]),process.argv[3],process.argv[4]);
module.exports={run,opts};
