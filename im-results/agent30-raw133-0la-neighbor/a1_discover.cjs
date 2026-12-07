/* Deterministic discovery for any exact six-hole A1 sibling; not proof. */
const fs=require("node:fs"),path=require("node:path"),d=require("./discover.cjs"),e=require("./ancestor5.cjs");
const root=process.argv[4],slot=Number(process.argv[5]),query=Number(process.argv[6]);
const check=d.scan(d.parse(root),1000);
if(check[0]!=="hole"||check[1]!==query||check[2]!==slot)throw Error("root query mismatch");
const opts={root,target:"not-a-target",slot,query,fastOnly:true,noCert:true,extraSpecCount:0,limit:12000,fallback:20000};
const x=Number(process.argv[2]),dir=process.argv[3];
const b=e.buildBranch(d,x,opts);
fs.mkdirSync(dir,{recursive:true});
const rec={x:b.x,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,recipe:b.recipe,residual:b.residual};
fs.writeFileSync(path.join(dir,String(x).padStart(2,"0")+".json"),JSON.stringify(rec,null,2)+"\n");
console.log(JSON.stringify({x:b.x,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,residual:b.residual}));
