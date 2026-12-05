/* F23: exact frozen discovery, plus the 29 new descriptor refinements.
   The final D1 cylinder is discharged by the original-source late-query theorem. */
const fs=require("node:fs"),path=require("node:path"),d=require("./discover.cjs"),e=require("./ancestor5.cjs"),
      emitter=require("./emit_ancestor.cjs"),grouped=require("./grouped_far.cjs");
const opts0=require("./ancestor6_f11_discover.cjs").opts;
const move=Number(process.argv[2]),dest=process.argv[3],source=process.argv[4],id=String(move).padStart(2,"0");
if(!Number.isInteger(move)||move<0||move>23)throw Error("bad move");
const prior=JSON.parse(fs.readFileSync(path.join(source,"discovery",id+".json"),"utf8"));
const discovery=JSON.parse(fs.readFileSync(path.join(source,"discovery","summary.json"),"utf8"));
const extra=JSON.parse(fs.readFileSync(path.join(source,"extra","summary.json"),"utf8"));
if(extra.length!==30 || discovery.residual.length!==30 || new Set(extra.map(x=>x.t)).size!==30 ||
   JSON.stringify(extra.map(x=>x.t))!==JSON.stringify(discovery.residual))throw Error("refinement roster mismatch");
const leaf="1RB0LF1RC0RE0RD1RB1LE---0LA0RF0RD1RF";
if(extra.filter(x=>x.result[0]==="unknown").map(x=>x.t).join()!==leaf)throw Error("unexpected open table");
const recipe={...prior.recipe};
for(const x of extra)if(x.result[0]!=="unknown"&&Object.hasOwn(recipe,x.t)){
  if(JSON.stringify(recipe[x.t])!==JSON.stringify(["unknown"]))throw Error("unexpected original descriptor");
  recipe[x.t]=x.result;
}
const root="1RB0LF1RC---0RD---1LE---0LA------1RF";
const opts={...opts0,root,target:root,noCert:false,cutBudget:240,prefix:"Raw133A10F23X",namespace:"BB6.Agent10Raw133F23X",branchPrefix:"Raw133A10F23Branch"};
let summary=null;
opts.emitBank=(batch,prefix,namespace,d)=>{let g=grouped.emitBank(batch,prefix,namespace,d,e);summary=g.summary;return g};
const b=e.buildBranch(d,move,opts,recipe);
const expected=move===9?[leaf]:[];
if(b.child!==prior.child||JSON.stringify(b.residual)!==JSON.stringify(expected))throw Error("F23 roster changed");
const out=e.emitBranch(d,emitter,b,opts);
if(move===9){
  const file=opts.branchPrefix+id+".lean",ns=opts.namespace+id,tail="end "+ns+"\n";
  if(!out[file].endsWith(tail))throw Error("wrapper mismatch");
  out[file]="import F23LateQuery\n"+out[file].slice(0,-tail.length)+
    "theorem child_cover_at_60m : Cover (WeightedBound 60000000) actualChild := by\n"+
    "  apply child_cover_of_residuals 60000000 (by decide +kernel)\n"+
    "  intro t ht\n  simp only [targetTables,List.mem_singleton] at ht\n  subst t\n"+
    "  exact (BB6.Agent10F23LateQuery.exact_weighted_max 60000000).2 (by decide +kernel)\n"+
    "#print axioms child_cover_at_60m\n"+tail;
}
fs.mkdirSync(dest,{recursive:true});
for(const [name,s] of Object.entries(out)){
  if(/\bNaN\b/.test(s))throw Error("invalid generated Lean literal in "+name);
  fs.writeFileSync(path.join(dest,name),s);
}
fs.writeFileSync(path.join(dest,"recipe.json"),JSON.stringify({move:id,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,residual:b.residual,sharing:summary},null,2)+"\n");
