/* Replay F11's frozen first-pass recipes, replacing ONLY its 39 solved
   residual descriptors; the two ternary literals are discharged by source. */
const fs=require("node:fs"),path=require("node:path"),d=require("./discover.cjs"),e=require("./ancestor5.cjs"),emitter=require("./emit_ancestor.cjs"),grouped=require("./grouped_far.cjs");
const extra=require("./ancestor6-recipes/f11/extra-summary.json"),opts0=require("./ancestor6_f11_discover.cjs").opts;
const move=Number(process.argv[2]),dest=process.argv[3],source=process.argv[4],id=String(move).padStart(2,"0");
const prior=JSON.parse(fs.readFileSync(path.join(source,id+".json"),"utf8"));
const recipe={...prior.recipe};
for(const x of extra)if(x.result[0]!=="unknown"&&Object.hasOwn(recipe,x.t)){
  if(JSON.stringify(recipe[x.t])!==JSON.stringify(["unknown"]))throw Error("unexpected original descriptor");
  recipe[x.t]=x.result;
}
const opts={...opts0,target:opts0.root,noCert:false,cutBudget:240,prefix:"Raw133A10F11X",namespace:"BB6.Agent10Raw133F11X",branchPrefix:"Raw133A10F11Branch"};
let summary=null;
opts.emitBank=(batch,prefix,namespace,d)=>{let g=grouped.emitBank(batch,prefix,namespace,d,e);summary=g.summary;return g};
const b=e.buildBranch(d,move,opts,recipe);
const expected=prior.residual.filter(t=>extra.find(x=>x.t===t).result[0]==="unknown");
if(b.child!==prior.child||JSON.stringify(b.residual)!==JSON.stringify(expected))throw Error("F11 roster changed");
const out=e.emitBranch(d,emitter,b,opts);
if(b.residual.length){
  const indices=b.residual.map(t=>extra.find(x=>x.t===t).i);
  if(indices.some(i=>i>1))throw Error("unproved residual");
  const file=opts.branchPrefix+id+".lean",ns=opts.namespace+id,tail="end "+ns+"\n";
  if(!out[file].endsWith(tail))throw Error("wrapper mismatch");
  const tactics=indices.map(i=>"exact BB6.Agent10F11Ternary.p"+i+"_cover B");
  out[file]="import F11TernaryCarryProof\n"+out[file].slice(0,-tail.length)+
    "theorem child_cover (B : Nat) (hb : 1000000 ≤ B) : Cover (WeightedBound B) actualChild := by\n"+
    "  apply child_cover_of_residuals B hb\n  intro t ht\n  simp only [targetTables,List.mem_cons,List.mem_nil_iff,or_false] at ht\n"+
    (indices.length===1?"  subst t\n  "+tactics[0]+"\n":"  rcases ht with "+indices.map(()=> "h").join("|")+"\n"+tactics.map(s=>"  · subst t\n    "+s+"\n").join(""))+
    "#print axioms child_cover\n"+tail;
}
fs.mkdirSync(dest,{recursive:true});
for(const [name,s] of Object.entries(out)){
  if(/\bNaN\b/.test(s))throw Error("invalid generated Lean literal in "+name);
  fs.writeFileSync(path.join(dest,name),s);
}
fs.writeFileSync(path.join(dest,"recipe.json"),JSON.stringify({move:id,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,residual:b.residual,sharing:summary},null,2)+"\n");
