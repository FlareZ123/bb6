/* Replay only the frozen F14 discovery and 49 targeted descriptors. */
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),d=require("./discover.cjs"),e=require("./ancestor5.cjs"),emitter=require("./emit_ancestor.cjs"),grouped=require("./grouped_far.cjs");
const cfg=require("./ancestor6-recipes/f14/targeted.json");
const move=Number(process.argv[2]),dest=process.argv[3],source=process.argv[4],id=String(move).padStart(2,"0");
const all=Array.from({length:24},(_,i)=>JSON.parse(fs.readFileSync(path.join(source,String(i).padStart(2,"0")+".json"),"utf8")));
const roster=all.flatMap(b=>b.residual);
if(roster.length!==50||new Set(roster).size!==50||crypto.createHash("sha256").update(roster.join("\n")).digest("hex")!==cfg.roster_sha256)throw Error("F14 frozen roster mismatch");
if(cfg.descriptors.length!==50)throw Error("descriptor count");
const prior=all[move],recipe={...prior.recipe};
for(let i=0;i<roster.length;i++){
  const t=roster[i],x=cfg.descriptors[i];
  if(Object.hasOwn(recipe,t)){
    if(JSON.stringify(recipe[t])!=='["unknown"]')throw Error("unexpected original descriptor");
    if(x[0]!=="unknown"){
      if(x[0]!=="far")throw Error("invalid descriptor "+JSON.stringify(x));
      recipe[t]=x;
    }
  }
}
const root="1RB0LF1RC---0RD---1LE---0LA------1LC";
const opts={root,target:root,slot:7,query:8,fastOnly:true,noCert:false,limit:12000,fallback:20000,extraSpecCount:0,cutBudget:240,prefix:"Raw133A10F14X",namespace:"BB6.Agent10Raw133F14X",branchPrefix:"Raw133A10F14Branch"};
let summary=null;
opts.emitBank=(batch,prefix,namespace,d)=>{let g=grouped.emitBank(batch,prefix,namespace,d,e);summary=g.summary;return g};
const b=e.buildBranch(d,move,opts,recipe);
const expected=prior.residual.filter(t=>cfg.descriptors[roster.indexOf(t)][0]==="unknown");
if(b.child!==prior.child||JSON.stringify(b.residual)!==JSON.stringify(expected))throw Error("F14 exact roster changed");
const out=e.emitBranch(d,emitter,b,opts);
fs.mkdirSync(dest,{recursive:true});
for(const [name,s] of Object.entries(out)){
  if(/\bNaN\b/.test(s))throw Error("invalid generated Lean literal in "+name);
  fs.writeFileSync(path.join(dest,name),s);
}
fs.writeFileSync(path.join(dest,"recipe.json"),JSON.stringify({move:id,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,residual:b.residual,sharing:summary},null,2)+"\n");
