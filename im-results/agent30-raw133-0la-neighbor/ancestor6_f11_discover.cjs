/* Fast discovery for exact F1=0RF and F1=1RF siblings. Keep recipe and residual
   literal roster, not just aggregate counts. No theorem is claimed here. */
const fs=require("node:fs"),path=require("node:path"),d=require("./discover.cjs"),e=require("./ancestor5.cjs");
const opts={root:"1RB0LF1RC---0RD---1LE---0LA------0RF",target:"not-a-target",
  slot:10,query:7,fastOnly:true,noCert:true,extraSpecCount:0,limit:12000,fallback:20000};
function run(x,dir,family="f11"){
  const configs={f11:[11,10,7],f23:[23,10,7],f08:[8,5,12],f09:[9,5,11],f10:[10,7,11],f14:[14,7,8],f15:[15,5,11],f16:[16,5,10],f17:[17,10,7],f19:[19,7,9],f20:[20,10,11],f22:[22,10,9]};
  if(!Object.hasOwn(configs,family))throw Error("unsupported family "+family);
  if(!Number.isInteger(x)||x<0||x>=24)throw Error("invalid ordinary move index "+x);
  const [i,slot,query]=configs[family];
  const action=String(Number(i>=12))+(i%12>=6?"R":"L")+String.fromCharCode(65+i%6);
  const selected={...opts,root:"1RB0LF1RC---0RD---1LE---0LA------"+action,slot,query};
  const b=e.buildBranch(d,x,selected);
  const rec={x:b.x,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,recipe:b.recipe,residual:b.residual};
  fs.mkdirSync(dir,{recursive:true});
  fs.writeFileSync(path.join(dir,String(x).padStart(2,"0")+".json"),JSON.stringify(rec,null,2)+"\n");
  console.log(family.toUpperCase()+"_DISCOVERY",JSON.stringify({x:b.x,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,residual:b.residual}));
}
if(require.main===module)run(Number(process.argv[2]),process.argv[3],process.argv[4]);
module.exports={run,opts};
