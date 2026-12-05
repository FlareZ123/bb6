/* Replay exact existing leaf recipes, with shared transition-choice FAR banks. */
const fs=require("node:fs"),path=require("node:path"),d=require("./discover.cjs"),
      e=require("./ancestor5.cjs"),emitter=require("./emit_ancestor.cjs"),
      grouped=require("./grouped_far.cjs");
function generate(family,move,dest,cutBudget){
  const id=String(move).padStart(2,"0");
  if(!/^(a5|f1ra|f06|f07|f13|f02|f05|f01|f03|f21)$/.test(family)||!Number.isInteger(move)||move<0||move>23)throw Error("bad replay selection");
  const opts=family==="a5"?{}:family==="f1ra"?{...require("./ancestor6_1ra.cjs").opts}:family==="f21"?{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------1RD",target:"1RB0LF1RC---0RD---1LE---0LA------1RD",slot:9,query:8,prefix:"Raw133A10F21X",namespace:"BB6.Agent10Raw133F21X",branchPrefix:"Raw133A10F21Branch"}:family==="f03"?{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------0LD",target:"1RB0LF1RC---0RD---1LE---0LA------0LD",slot:5,query:11,prefix:"Raw133A30F03X",namespace:"BB6.Agent30Raw133F03X",branchPrefix:"Raw133A30F03Branch"}:family==="f01"?{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------0LB",target:"1RB0LF1RC---0RD---1LE---0LA------0LB",slot:10,query:12,prefix:"Raw133A30F01X",namespace:"BB6.Agent30Raw133F01X",branchPrefix:"Raw133A30F01Branch"}:family==="f05"?{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------0LF",slot:10,query:7,prefix:"Raw133A10F05X",namespace:"BB6.Agent10Raw133F05X",branchPrefix:"Raw133A10F05Branch"}:family==="f02"?{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------0LC",query:12,prefix:"Raw133A10F02X",namespace:"BB6.Agent10Raw133F02X",branchPrefix:"Raw133A10F02Branch"}:family==="f13"?{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------1LB",query:8,prefix:"Raw133A10F13X",namespace:"BB6.Agent10Raw133F13X",branchPrefix:"Raw133A10F13Branch"}:family==="f06"?{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------0RA",prefix:"Raw133A10F06X",namespace:"BB6.Agent10Raw133F06X",branchPrefix:"Raw133A10F06Branch"}:{...require("./ancestor6_1ra.cjs").opts,root:"1RB0LF1RC---0RD---1LE---0LA------0RB",slot:7,prefix:"Raw133A10F07X",namespace:"BB6.Agent10Raw133F07X",branchPrefix:"Raw133A10F07Branch"};
  if(cutBudget)opts.cutBudget=cutBudget;
  let summary=null;
  opts.emitBank=(batch,prefix,namespace,d)=>{
    const g=grouped.emitBank(batch,prefix,namespace,d,e);
    summary=g.summary;return g;
  };
  const recipe=path.join(__dirname,family==="a5"?"ancestor5-recipes":family==="f1ra"?"ancestor6-1ra-recipes":"ancestor6-recipes/"+family,id+".json");
  const prior=JSON.parse(fs.readFileSync(recipe,"utf8"));
  const recipeMap={...prior.recipe};
  if(family==="f01"||family==="f03") for(const q of (prior.extra??[])){if(!prior.residual.includes(q.t)||recipeMap[q.t]?.[0]!=="unknown")throw Error("bad refinement "+q.t);recipeMap[q.t]=q.result;}
  const b=e.buildBranch(d,move,opts,recipeMap);
  const expected=(family==="f01"||family==="f03")?(prior.extra??[]).filter(q=>q.result[0]==="unknown").map(q=>q.t):prior.residual;
  if(JSON.stringify(b.residual)!==JSON.stringify(expected))throw Error("residual roster changed "+id);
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
  if(family==="f05" && b.residual.length){
    const roster=JSON.parse(fs.readFileSync(path.join(__dirname,"ancestor6-recipes/f05/summary.json"),"utf8")).residual;
    const solved=new Set([2,3,4,5,6,7,8,9,10,11,12,13,16,17,19,20,21]);
    const remaining=b.residual.filter(t=>!solved.has(roster.indexOf(t)));
    if(b.residual.some(t=>!roster.includes(t)))throw Error("unexpected F05 frontier");
    const file=opts.branchPrefix+id+".lean",ns=opts.namespace+id,tail="end "+ns+"\n";
    const tb=t=>"forgetHaltRows (literal ["+d.parse(t).map(x=>x<0?"none":"some ⟨"+(x>=12)+","+(x%12>=6)+","+(x%6)+"⟩").join(", ")+"])";
    const tactics=b.residual.map(t=>{
      const i=roster.indexOf(t),p=String(i).padStart(2,"0");
      return solved.has(i)?"exact BB6.Agent10F05"+(i<=10?"B":i===21?"Mixed":"TG")+".p"+p+"_cover B":"exact hs _ (by simp [remainingTables])";
    });
    const name=remaining.length?"child_cover_of_remaining":"child_cover";
    out[file]="import F05BCounterProof\nimport F05TernaryGrowthProof\nimport F05MixedCounterProof\n"+out[file].slice(0,-tail.length)+
      "def remainingTables : List PartialMachine := ["+remaining.map(tb).join(",\n")+"]\n"+
      "theorem "+name+" (B : Nat) (hb : 1000000 ≤ B) "+(remaining.length?"(hs : ∀ t ∈ remainingTables, Cover (WeightedBound B) t) ":"")+": Cover (WeightedBound B) actualChild := by\n"+
      "  apply child_cover_of_residuals B hb\n  intro t ht\n  simp only [targetTables,List.mem_cons,List.mem_nil_iff,or_false] at ht\n"+
      (b.residual.length===1?"  subst t\n  "+tactics[0]+"\n":"  rcases ht with "+b.residual.map(()=> "h").join("|")+"\n"+tactics.map(s=>"  · subst t\n    "+s+"\n").join(""))+
      "#print axioms "+name+"\n"+tail;
  }
  fs.mkdirSync(dest,{recursive:true});
  for(const [name,source] of Object.entries(out))fs.writeFileSync(path.join(dest,name),source);
  const result={family,move:id,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,residual:b.residual,sharing:summary};
  fs.writeFileSync(path.join(dest,"recipe.json"),JSON.stringify(result,null,2)+"\n");
  console.log(JSON.stringify(result));
}
if(require.main===module)generate(process.argv[2],Number(process.argv[3]),process.argv[4],Number(process.argv[5]||0));
module.exports={generate};
