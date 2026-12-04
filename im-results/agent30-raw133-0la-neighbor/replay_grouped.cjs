/* Replay exact existing leaf recipes, with shared transition-choice FAR banks. */
const fs=require("node:fs"),path=require("node:path"),d=require("./discover.cjs"),
      e=require("./ancestor5.cjs"),emitter=require("./emit_ancestor.cjs"),
      grouped=require("./grouped_far.cjs");
function generate(family,move,dest,cutBudget){
  const id=String(move).padStart(2,"0");
  if(!/^(a5|f1ra|f06|f07|f13|f02)$/.test(family)||!Number.isInteger(move)||move<0||move>23)throw Error("bad replay selection");
  const opts=family==="a5"?{}:family==="f1ra"?{...require("./ancestor6_1ra.cjs").opts}:family==="f02"?{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------0LC",query:12,prefix:"Raw133A10F02X",namespace:"BB6.Agent10Raw133F02X",branchPrefix:"Raw133A10F02Branch"}:family==="f13"?{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------1LB",query:8,prefix:"Raw133A10F13X",namespace:"BB6.Agent10Raw133F13X",branchPrefix:"Raw133A10F13Branch"}:family==="f06"?{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------0RA",prefix:"Raw133A10F06X",namespace:"BB6.Agent10Raw133F06X",branchPrefix:"Raw133A10F06Branch"}:{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------0RB",slot:7,prefix:"Raw133A10F07X",namespace:"BB6.Agent10Raw133F07X",branchPrefix:"Raw133A10F07Branch"};
  if(cutBudget)opts.cutBudget=cutBudget;
  let summary=null;
  opts.emitBank=(batch,prefix,namespace,d)=>{
    const g=grouped.emitBank(batch,prefix,namespace,d,e);
    summary=g.summary;return g;
  };
  const recipe=path.join(__dirname,family==="a5"?"ancestor5-recipes":family==="f1ra"?"ancestor6-1ra-recipes":"ancestor6-recipes/"+family,id+".json");
  const prior=JSON.parse(fs.readFileSync(recipe,"utf8"));
  const b=e.buildBranch(d,move,opts,prior.recipe);
  if(JSON.stringify(b.residual)!==JSON.stringify(prior.residual))throw Error("residual roster changed "+id);
  if(b.child!==prior.child)throw Error("child table changed "+id);
  const out=e.emitBranch(d,emitter,b,opts);
  if(family==="f02" && b.residual.length){
    const leaves={
      "10":["1RB0LF1RC---0RD0RE1LE1RC0LA0LD1LA0LC","F02AlternatingGrowth","BB6.Agent10F02AlternatingGrowth"],
      "15":["1RB0LF1RC0RB0RD1LD1LE1LA0LA---1RF0LC","F02CorrelatedProof","BB6.Agent10F02Correlated"]
    };
    const leaf=leaves[id];
    if(!leaf||JSON.stringify(b.residual)!==JSON.stringify([leaf[0]]))throw Error("unexpected F02 frontier "+id);
    const file=opts.branchPrefix+id+".lean",ns=opts.namespace+id;
    const tail="end "+ns+"\n";
    if(!out[file].endsWith(tail))throw Error("unexpected branch wrapper");
    out[file]="import "+leaf[1]+"\n"+out[file].slice(0,-tail.length)+
      "theorem child_cover (B : Nat) (hb : 1000000 ≤ B) : Cover (WeightedBound B) actualChild := by\n"+
      "  apply child_cover_of_residuals B hb\n"+
      "  intro t ht\n  simp only [targetTables,List.mem_singleton] at ht\n  subst t\n"+
      "  exact "+leaf[2]+".cover B\n#print axioms child_cover\n"+tail;
  }
  fs.mkdirSync(dest,{recursive:true});
  for(const [name,source] of Object.entries(out))fs.writeFileSync(path.join(dest,name),source);
  const result={family,move:id,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,residual:b.residual,sharing:summary};
  fs.writeFileSync(path.join(dest,"recipe.json"),JSON.stringify(result,null,2)+"\n");
  console.log(JSON.stringify(result));
}
if(require.main===module)generate(process.argv[2],Number(process.argv[3]),process.argv[4],Number(process.argv[5]||0));
module.exports={generate};
