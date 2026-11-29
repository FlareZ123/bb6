'use strict';
const fs=require('node:fs');
function buildForest(roster,w,m,p){
 const groups=roster.trim().split(/\r?\n\s*\r?\n/).map(x=>x.trim().split(/\r?\n/).map(y=>y.trim()));
 const pending=new Set([24,104,170,208,247,272,336,378,485]);
 const removed=new Map();for(const c of w.components){if(!removed.has(c.group))removed.set(c.group,new Set());for(const i of c.indices)if(i!==c.dominator)removed.get(c.group).add(i)}
 const all=[...m.dom.map(e=>({...e,kind:"pointwise"})),...p.novel.map(e=>({...e,kind:"potential"}))];
 const result=[];
 for(let g=1;g<=groups.length;g++){if(pending.has(g))continue;const members=groups[g-1].map((s,j)=>({s,j})).filter(x=>!removed.get(g)?.has(x.j));const ids=members.map(x=>x.j);const adj=new Map(ids.map(j=>[j,all.filter(e=>e.group===g&&e.from===j)]));const reach=(s,t)=>{const todo=[s],seen=new Set();while(todo.length){const x=todo.pop();if(x===t)return true;if(seen.has(x))continue;seen.add(x);for(const e of adj.get(x))todo.push(e.to)}return false};const selected=ids.filter(j=>!ids.some(k=>j!==k&&reach(j,k)&&(!reach(k,j)||k<j)));
 const known=new Set(selected),edges=[];while(known.size<ids.length){let changed=false;for(const e of all)if(e.group===g&&!known.has(e.from)&&known.has(e.to)){if(!ids.includes(e.from)||!ids.includes(e.to))throw Error("bad member");known.add(e.from);edges.push(e);changed=true}if(!changed)throw Error("no closure")}
 result.push({group:g,members,selected,edges});
 }
 return result;
}
function renderForest(groups){
 const q=JSON.stringify,head="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace BB6.RosterMacro\nopen BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage\nopen BB6.RosterMerge (literal)\nopen BB6.ProofRosterReduction\n";
 const files={},partImports=[],refs=[];let part=[],num=0;
 const leanList=xs=>"["+xs.map(q).join(", ")+"]";
 const name=e=>`G${e.group}_${e.from}_${e.to}`;
 function renderEdge(e){const rows=Array.from({length:36},(_,i)=>{const row=e.rules.find(x=>x.pair===i);return row?`some ⟨0, [${row.costs.join(",")} ]⟩`:"none"}).join(",\n  ");return `namespace ${name(e)}
def cert : Certificate := ⟨${q(e.first)}, ${q(e.second)}, ${!!e.flip1}, ${!!e.flip2}, ${e.merge.a}, ${e.merge.b}, ${e.radius}, ${e.limit}, [
  ${rows}]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert ${e.delay1} ${e.delay2} := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B ${e.delay1} ${e.delay2} root (by decide) (by decide) h
end ${name(e)}
`}
 function flush(){if(!part.length)return;const module=`MacroForestPart${String(++num).padStart(2,"0")}`;partImports.push(module);files[module+".lean"]="import MacroForestCore\nimport MacroPotentialNine\n\n"+head+"\n"+part.join("\n")+"\nend BB6.RosterMacro\n";part=[]}
 let count=0;
 for(const g of groups){
  if(!g.edges.length){refs.push(`identity weightedP ${leanList(g.members.map(x=>x.s))}`);continue}
  if(count+g.edges.length>20&&part.length){flush();count=0}
  const edges=g.edges.filter(e=>e.kind==="pointwise").map(renderEdge);
  const edgeTerms=g.edges.map(e=>`⟨${name(e)}.cert.first, ${name(e)}.cert.second, ${name(e)}.WeightedTransfer⟩`);
  const s=`def group${g.group} : GroupReduction weightedP :=
  byEdges weightedP ${leanList(g.members.map(x=>x.s))}
    ${leanList(g.selected.map(j=>g.members.find(x=>x.j===j).s))}
    [${edgeTerms.join(",\n     ")}] (by decide)\n`;
  part.push(...edges,s);count+=g.edges.length;refs.push(`group${g.group}`);
 }
 flush();
 files["MacroForestCore.lean"]="import MacroWeighted\nimport ProofRosterReduction\n\n"+head+"\ndef weightedP (B : Nat) (s : String) : Prop := WeightedBound B (toAgent8Machine (literal s))\n\nend BB6.RosterMacro\n";
 files["MacroRosterReduction.lean"]=partImports.map(x=>"import "+x).join("\n")+"\n\n"+head+"\ndef groups : List (GroupReduction weightedP) := [\n  "+refs.join(",\n  ")+"]\n\ndef originalRoster : List String := original weightedP groups\ndef selectedRoster : List String := selected weightedP groups\n\ntheorem original_count : originalRoster.length = 865 := by decide\ntheorem selected_count : selectedRoster.length = 684 := by decide\n\ntheorem WeightedRosterReduction (B : Nat) (h : BoundedList weightedP B selectedRoster) :\n    BoundedList weightedP B originalRoster := reduce weightedP groups B h\n\n#print axioms WeightedRosterReduction\n#print axioms original_count\n#print axioms selected_count\nend BB6.RosterMacro\n";
 return files;
}
const base='im-results/agent20-roster-merge/';
const read=p=>JSON.parse(fs.readFileSync(base+p,'utf8'));
const groups=buildForest(fs.readFileSync('resources/11-29-2026-BB6_holdouts_1094_eqv_515.txt','utf8'),read('weighted.json'),read('macro-merges.json'),read('macro-potential.json'));
for(const [name,source] of Object.entries(renderForest(groups)))fs.writeFileSync(base+name,source);
fs.writeFileSync(base+'macro-forest.json',JSON.stringify(groups.map(g=>({group:g.group,members:g.members,selected:g.selected,edges:g.edges.map(e=>({from:e.from,to:e.to,kind:e.kind}))})))+'\n');
