/* Replay the F1=1RA five-hole sibling of the six-hole Raw133 ancestor.
   The compiler checks every generated cut and FAR certificate; this is only discovery. */
const fs=require("node:fs"),path=require("node:path"),d=require("./discover.cjs"),
      e=require("./ancestor5.cjs"),emitter=require("./emit_ancestor.cjs");
const opts={root:"1RB0LF1RC---0RD---1LE---0LA------1RA",target:"1RB0LF1RC---0RD---1LE---0LA------1LA",
  slot:5,query:9,prefix:"Raw133A10F1RAX",namespace:"BB6.Agent10Raw133F1RAX",branchPrefix:"Raw133A10F1RABranch",extraSpecCount:200,extraStateLimit:12000};
function generate(i,dest){
  const id=String(i).padStart(2,"0");
  const prior=JSON.parse(fs.readFileSync(path.join(__dirname,"ancestor6-1ra-recipes",id+".json"),"utf8"));
  const b=e.buildBranch(d,i,opts,prior.recipe);
  if(b.child!==prior.child||b.residual.length||JSON.stringify(b.stats)!==JSON.stringify(prior.stats))throw Error("recipe mismatch "+id);
  fs.mkdirSync(dest,{recursive:true});
  for(const [name,source] of Object.entries(e.emitBranch(d,emitter,b,opts)))fs.writeFileSync(path.join(dest,name),source);
  console.log(JSON.stringify({i,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates}));
}
if(require.main===module)generate(Number(process.argv[2]),process.argv[3]);
module.exports={generate,opts};
