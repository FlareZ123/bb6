'use strict';
function generateGuardedForest(index,forest,witnesses){
 const key=x=>`${x.group}:${x.from}:${x.to}`;
 const byWitness=new Map(witnesses.map(x=>[key(x),x]));
 const seeds=new Set(forest.seed_ids);
 const delay=s=>{let t=s.replace(/_/g,"").match(/.{3}/g);let max=0;for(let q=0;q<6;q++){let p=q,n=0,seen=new Set();while(p!==0&&!seen.has(p)&&t[2*p][0]==="0"){seen.add(p);p=t[2*p].charCodeAt(2)-65;n++}if(p===0)max=Math.max(max,n)}return max};
 const tag=w=>`G${w.group}_${w.from}_${w.to}`;
 function moduleSource(w){
   const table=Array.from({length:36},()=>Array(128).fill(0));
   for(const [id,a,b] of w.rules){if(id>=36*128||a<=0||a>31||b<=0||b>31||table[Math.floor(id/128)][id%128])throw Error("invalid rule");table[Math.floor(id/128)][id%128]=32*a+b}
   const rows=table.map(t=>t.some(Boolean)?`[${t.join(",")}]`:"[]");
   const d1=delay(w.first),d2=delay(w.second);
   return `namespace ${tag(w)}
def cert : GuardCertificate where
  first := "${w.first}"
  second := "${w.second}"
  flip₁ := false
  flip₂ := ${w.flip?"true":"false"}
  a := ${w.root[0]}
  b := ${w.root[1]}
  radius := 3
  costs := [
${rows.map(z=>"    "+z).join(",\n")}
  ]
theorem valid : GuardRulesCheck cert := by decide +kernel
theorem rootValid : GuardRootCheck cert ${d1} ${d2} := by decide +kernel
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) := by
  apply guarded_certificate_weighted_bound cert valid B ${d1} ${d2} rootValid
  · decide +kernel
  · decide +kernel
  · exact h
end ${tag(w)}
`
 }
 const used=forest.forest.map(e=>{const w=byWitness.get(key(e));if(!w||w.to!==e.premiseRoot||w.from!==e.conclusionRoot)throw Error("non-direct root transfer");return w});
 const pilot=used.find(w=>w.group===7&&w.from===8&&w.to===9);
 if(!pilot)throw Error("pilot omitted");
 const remaining=used.filter(w=>w!==pilot);
 const files={},partNames=[];
 for(let i=0;i<remaining.length;i+=7){const name=`GuardedForestPart${String(i/7+1).padStart(2,"0")}`;partNames.push(name);files[name+".lean"]=`import GuardedCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.RosterGuarded
open BB6.Coverage
open BB6.RosterMerge (literal)
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6Coverage
${remaining.slice(i,i+7).map(moduleSource).join("\n")}
end BB6.RosterGuarded
`}
 const groups=new Map();for(const x of index.nodes)if(x.selected){if(!groups.has(x.group))groups.set(x.group,[]);groups.get(x.group).push(x)}
 const list=xs=>`[${xs.map(x=>JSON.stringify(x.table)).join(", ")}]`;
 let defs=[],terms=[];
 for(const [g,xs] of groups){const es=used.filter(w=>w.group===g),ys=xs.filter(x=>seeds.has(`${g}:${x.local_index}`));
   if(!es.length){if(xs.length!==ys.length)throw Error("missing edge");terms.push(`identity weightedP ${list(xs)}`);continue}
   defs.push(`def group${g} : GroupReduction weightedP :=
  BB6.RosterMacro.byEdges weightedP ${list(xs)} ${list(ys)} [
${es.map(w=>`    ⟨${JSON.stringify(w.first)}, ${JSON.stringify(w.second)}, ${tag(w)}.WeightedTransfer⟩`).join(",\n")}
  ] (by decide +kernel)`);
   terms.push(`group${g}`);
 }
 files["GuardedRosterReduction.lean"]=`import GuardedPilotG7
${partNames.map(x=>"import "+x).join("\n")}
import CombinedRosterReduction

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.RosterGuarded
open BB6.RosterMacro (weightedP)
open BB6.ProofRosterReduction
${defs.join("\n\n")}

def groups : List (GroupReduction weightedP) := [
${terms.map(x=>"  "+x).join(",\n")}
]
def originalRoster : List String := original weightedP groups
def selectedRoster : List String := selected weightedP groups

theorem original_count : originalRoster.length=684 := by decide +kernel
theorem selected_count : selectedRoster.length=631 := by decide +kernel
theorem middle_eq : BB6.RosterCombined.selectedRoster=originalRoster := by decide +kernel

/-- The guarded stage composes with the exact accepted primitive and macro forests. -/
theorem WeightedRosterReduction (B : Nat) (h : BoundedList weightedP B selectedRoster) :
    BoundedList weightedP B BB6.RosterCombined.originalRoster := by
  apply BB6.RosterCombined.WeightedRosterReduction B
  rw [middle_eq]
  exact reduce weightedP groups B h

#print axioms WeightedRosterReduction
#print axioms middle_eq
end BB6.RosterGuarded
`;
 return files;
}
if(require.main===module){const fs=require('node:fs'),p=__dirname+'/';const read=n=>JSON.parse(fs.readFileSync(p+n,'utf8'));const d=generateGuardedForest(read('macro-source-scc-index.json'),read('guarded-window-forest.json'),['guarded-window-witnesses-0-400.json','guarded-window-witnesses-400-1000.json','guarded-window-witnesses-1000-1828.json'].flatMap(n=>read(n).hits));for(const [n,s] of Object.entries(d))fs.writeFileSync(p+n,s);}
module.exports={generateGuardedForest};
