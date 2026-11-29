// Append a counted primitive-step version of the exact original cell rules.
// Run after group247-sweep-patch.cjs. Original proof source remains unchanged.
// Derived original rule bodies copyright (c) 2026 Google LLC, Apache 2.0.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const original = process.argv[2];
const s=fs.readFileSync(original,"utf8");
assert(s.includes("private theorem clockHaltSweeps :"));
assert(!s.includes("private theorem clock_sim_init"));
function extract(name){
  const start=s.indexOf("private theorem "+name+" ");
  assert(start>=0,name);
  const end=s.indexOf("\nprivate ",start+1);
  assert(end>=0,"end "+name);
  return s.slice(start,end).trimEnd();
}
const rules=[
  ["sim_init",31],["rule_D_a",2],["rule_D_ab",11],["rule_D_bb",6],
  ["rule_C_a",2],["rule_C_b",4],["rule_D_grow",3],["rule_D_halt",2],
  ["rule_C_edge",6],["rule_A_b",2],["rule_A_a",2],["rule_A_c",6],
  ["rule_A_end",1],["rule_A_end0",1],["rule_B_start",6]
];
const load=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const parts=[load("Group247PrimitiveCore.lean")];
for(const [name,cost] of rules){
  let p=extract(name);
  p=p.replace(new RegExp("\\b"+name+"\\b"),"clock_"+name)
    .replace(/ReachesStar tm|ReachesPlus tm/g,"CReach tm "+cost)
    .replace(/HaltsFrom tm/g,"CHalt tm "+cost)
    .replace(/\bsymRun_(open|blankL|blankR|blank)_(star|plus)_of_eq\b/g,"clock_symRun_$1_$2_of_eq")
    .replace(/\bexact rule_A_end\b/g,"exact clock_rule_A_end");
  assert(!/\b(ReachesStar|ReachesPlus|HaltsFrom) tm\b/.test(p),name);
  parts.push(p);
}
parts.push(load("Group247PrimitiveSweep.lean"));
let os=extract("oscan_spec").replace("private theorem oscan_spec","private theorem clockOscan")
  .replace("ReachesPlus tm","CReach tm (6*v.length+1)")
  .replace("ReachesStar tm","CReach tm 6")
  .replace(/\bexact rule_A_end0\b/g,"exact clock_rule_A_end0")
  .replace(/exact (rule_A_[ab]) ([^\n]+)/g,"exact cReach_weaken (clock_$1 $2) (by decide)")
  .replace(/\bexact rule_A_c\b/g,"exact clock_rule_A_c")
  .replace("exact stepStar_stepPlus_stepPlus hstep (ih (rcP x) (y :: acc) u h)",
    "exact cReach_weaken (cReach_trans hstep (ih (rcP x) (y :: acc) u h)) (by simp only [List.length_cons]; omega)");
assert(os.includes("clockOscan")&&!os.includes("stepStar_stepPlus_stepPlus"));
parts.push(os,load("Group247PrimitiveFinish.lean"));
const marker="\nend BusyBeaver.M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA";
assert.equal(s.split(marker).length,2);
fs.writeFileSync(original,s.replace(marker,"\n\n"+parts.join("\n\n")+marker));
console.log("Appended counted primitive-step proof.");
