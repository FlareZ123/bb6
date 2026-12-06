/* Exact replay of four successful F22 residual certificates.
 * Macro candidates use Agent30's A-return solver and the single recorded
 * descriptor, not a new search. The emitted Lean source checks everything. */
const d=require("./discover.cjs"),e=require("./ancestor5.cjs"),
      g=require("./grouped_far.cjs"),macro=require("./f01_last_macro.cjs"),fs=require("fs");
const records={
  5: ["1RB0LF1RC---0RD0RB1LE0RE0LA0RE0LC1RE",["gram",9],"macro"],
  6: ["1RB0LF1RC---0RD0RB1LE0RE0LA1LC0LC1RE",["gram",9],"macro"],
  67:["1RB0LF1RC0RA0RD1RA1LE0RE0LA---1LA1RE",["modStack",["blockRle",3,2,2,1],2,"value"],"far"],
  114:["1RB0LF1RC0RB0RD0RF1LE1RF0LA---1LA1RE",["blockRle",6,4,2,1],"far"]
};
const i=Number(process.argv[2]),dest=process.argv[3];
if(!Object.hasOwn(records,i))throw Error("unknown residual");
const [t,spec,kind]=records[i],p="F22Hard"+i,ns="BB6.Agent10F22Hard"+i;
fs.mkdirSync(dest,{recursive:true});
const desc=spec[0]==="modStack"?e.modStack(d,...spec.slice(1)):(d[spec[0]]??e[spec[0]])(...spec.slice(1));
if(kind==="macro"){
  const out=macro.solve(t,ns,{descriptor:desc,depth:16,steps:100,leaves:8192,maxConfigs:12000});
  if(out.stats.dfa!==238||out.stats.macros!==82)throw Error("macro replay changed");
  require("./split_macro_certificate.cjs").split(require("./index_macro_certificate.cjs").indexed(out.source),p,ns,dest);
  console.log(JSON.stringify(out.stats));
}else{
  const cert=d.learn(d.parse(t),desc,40000);
  if(!cert)throw Error("FAR replay failed");
  const o=g.emitBank([{i,t,spec,cert}],p,ns,d,e,{unions:false});
  for(const [name,content] of Object.entries(o.out))fs.writeFileSync(dest+"/"+name,content);
  const id=String(i).padStart(4,"0"),name=o.bankMap[i];
  fs.writeFileSync(dest+"/"+p+".lean",
    "import "+name+"\nnamespace "+ns+"\n"+
    "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot\n"+
    "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"+
    "def parent : PartialMachine := table"+id+"\n"+
    "theorem cover (B : Nat) : Cover (WeightedBound B) parent := by\n"+
    "  apply Cover.leaf\n  intro m hm\n"+
    "  exact weighted_never B m (BB6.Agent10FARReuse.never_of_choices table"+id+" sharedCert0000 sharedChoices0000 sharedChecked0000 (by decide +kernel) m hm)\n"+
    "#print axioms cover\nend "+ns+"\n");
  console.log(JSON.stringify(o.summary));
}
