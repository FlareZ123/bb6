#!/usr/bin/env node
// Untrusted discovery; every leaf and split is checked in Lean.
import {makeBuilder} from "./select-whole-slices.mjs";
import {execFileSync} from "node:child_process";
import {mkdirSync,writeFileSync,readFileSync} from "node:fs";
import {join,resolve} from "node:path";
import assert from "node:assert/strict";

const out=resolve(process.argv[2]), far=resolve(process.argv[3]);
mkdirSync(out,{recursive:true});
const parent=[21,0,22,20,11,15,16,23,0,0,0,0], B=278;
const {build,choice}=makeBuilder(300);
const b=build(parent,20000);
const nn=16276,nr=412,nb=277,ne=2;
assert(b && b.nodes.length===nn && b.rows.length===nr && b.bound===nb);
const key=p=>p.join(",");
const witness=[30,3,["111111011"],[{"g":"1111"}],[["R","111111","","1111","1111",4,["011"],[]],4,["L","111111","1","1111","1111",4,["011"],[]],23],8,27];
const pumps=new Map([[key([21,18,22,20,11,15,16,23,7,14,2,0]),witness],[key([21,19,22,20,11,15,16,23,2,0,6,14]),witness]]);
let pending=b.rows.map((p,i)=>({p,i})),certs=new Map();
for(const limit of [4,5,6]){
 if(!pending.length)break;
 const input=pending.map(({p,i})=>[i,...p].join(" ")).join("\n")+"\n";
 const found=execFileSync(far,[String(limit)],{input,encoding:"utf8",maxBuffer:32*1024*1024}).trim().split("\n").map(JSON.parse);
 assert.equal(found.length,pending.length);
 for(const c of found)if(c.d!==undefined)certs.set(c.id,c);
 pending=pending.filter(({i})=>!certs.has(i));
}
assert.equal(certs.size,nr-ne);
assert.equal(pending.length,ne);
let j=0;
for(let i=0;i<b.nodes.length;i++)if(b.nodes[i][0]==="cap"){
 const p=b.rows[j],c=certs.get(j++),k=key(p);
 b.nodes[i]=c?["far",c]:["pump",pumps.get(k)];
 if(!c)assert(pumps.has(k),k);
}
assert.equal(j,nr);
const bits=s=>"["+[...s].map(b=>b==="1"?"true":"false").join(",")+"]";
function word(w){
 if(!w.length)return ".lit []";
 const pre=typeof w[0]==="string"?w[0]:"",rest=typeof w[0]==="string"?w.slice(1):w;
 return !rest.length?`.lit ${bits(pre)}`:`.periodic ${bits(pre)} ${bits(rest[0].g)} (${word(rest.slice(1))})`;
}
function pump(c){
 const [entry,q,l,r,actions,a,b]=c;
 return `⟨${entry},⟨${q},${word(l)},${word(r)}⟩,1,(${actions.map(op=>{
 if(typeof op==="number")return `List.replicate ${op} .step`;
 const [side,lp,rp,I,O,k,L,R]=op;
 return `[.${side==="L"?"left":"right"} ${bits(lp)} ${bits(rp)} ${bits(I)} ${bits(O)} (${word(L)}) (${word(R)}) ${k}]`;
 }).join(" ++ ")}),${a},${b}⟩`;
}
const pre=`set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan
`;
const arr=JSON.stringify;
const slot=s=>`(${s>>1},${!!(s&1)})`;
function emit(n){
 const [k,...a]=n;
 switch(k){
 case "split":return `.split ${slot(a[0])} ${arr(a[1])}`;
 case "halt":return `.leaf (.basic (.halt ${a[0]}))`;
 case "side":return `.leaf (.basic (.side ${a[0]} ${a[1]} ${a[2]} (${a[3]})))`;
 case "closed":return `.leaf (.basic (.closed ${a[0]} ${arr(a[1])}))`;
 case "last":return `.leaf (.last ${slot(a[0])} ${a[1]})`;
 case "far":{const c=a[0];return `.leaf (.far ${c.d} ${c.reflect} ⟨0,${arr(c.dfa)},${arr(c.m0)},${arr(c.m1)},${c.z}⟩)`;}
  case "pump":return `.leaf (.pump ${pump(a[0])})`;
 default:throw Error(k);
 }
}
const stem="Raw34D1RDC1LBB1RA", ns="BB6.Agent23"+stem;
const write=(name,s)=>writeFileSync(join(out,name+".lean"),s+"\n");
write(stem+"Core",`import Raw34CompactPlan\n${pre}`);
const MAX=250;
function leafDecl(childns,p,rootIndex,endIndex){
 const fuel=p.filter(x=>!x).length+1;
 const nodes=b.nodes.slice(rootIndex,endIndex).map(n=>n[0]==="split"?["split",n[1],n[2].map(k=>k-rootIndex)]:n);
 return `namespace ${childns}
def codes : List Nat := ${arr(p)}
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
${nodes.map(emit).join(",\n")}]
theorem checked : checkWith nodes [] (compactCheck ${B}) ${fuel} 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound ${B}) parent :=
  checkWith_sound nodes [] (compactCheck ${B}) (compactCheck_sound ${B})
    (by intro j row hj; simp at hj) ${fuel} 0 parent checked
#print axioms cover
end ${childns}`;
}
function emitTree(name,childns,p,rootIndex,endIndex){
 if(endIndex-rootIndex<=MAX){
  write(name,`import ${stem}Core\n${pre}\n${leafDecl(childns,p,rootIndex,endIndex)}`);
  return;
 }
 const [kind,s,children]=b.nodes[rootIndex];
 assert.equal(kind,"split");assert.equal(children.length,25);
 const names=[],imports=new Set([stem+"Core"]);
 let group=[],mass=0,groupNo=0;
 function flush(){
  if(!group.length)return;
  const gname=name+"G"+groupNo++;
  write(gname,`import ${stem}Core\n${pre}\n${group.join("\n")}`);
  imports.add(gname);group=[];mass=0;
 }
 for(let i=0;i<25;i++){
  const q=p.slice();q[s]=choice[i];
  const cname=name+"C"+String(i).padStart(2,"0"),cns=childns+".C"+i;
  names.push({name:cname,childns:cns});
  const u=children[i],v=children[i+1]??endIndex;
  if(v-u>MAX){emitTree(cname,cns,q,u,v);imports.add(cname);}
  else{
   if(mass+v-u>500 || group.length>=15)flush();
   group.push(leafDecl(cns,q,u,v));mass+=v-u;
  }
 }
 flush();
 write(name,`${[...imports].map(x=>"import "+x).join("\n")}
${pre}
namespace ${childns}
def codes : List Nat := ${arr(p)}
def parent : PartialMachine := table codes
def rows : List (List Nat) := [${names.map(x=>x.childns+".codes").join(", ")}]
def nodes : Array (PlanNode CompactCert) := #[
  .split ${slot(s)} ${arr(Array.from({length:25},(_,i)=>i+1))},
  ${Array.from({length:25},(_,i)=>".residual "+i).join(",\n  ")}]
theorem checked : checkWith nodes rows (compactCheck ${B}) 2 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound ${B}) parent := by
  apply checkWith_sound nodes rows (compactCheck ${B}) (compactCheck_sound ${B}) _ 2 0 parent checked
  intro j row hj
  have hm := List.mem_of_getElem? hj
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with ${names.map(()=>"rfl").join(" | ")}
${names.map(x=>"  · exact "+x.childns+".cover").join("\n")}
#print axioms cover
end ${childns}`);
}
emitTree(stem,ns,parent,0,b.nodes.length);
const att=[21,18,22,20,11,15,16,23,1,7,2,10];
write(stem+"Attained", `import ${stem}
${pre}
namespace ${ns}
def attainer : PartialMachine := table ${arr(att)}
def attainerMachine : Machine := fun s => (attainer s).getD none
theorem attained : ∃ m, compatible parent m ∧ HaltsAfter m 276 ∧ 1 ∈ delays (zeroNext m) 0 := by
  have hm : compatible attainer attainerMachine := by
    intro s t ht
    simp [attainerMachine,ht]
  exact ⟨attainerMachine,extendsTable_sound parent attainer (by decide) _ hm,
    finiteHaltCheck_exact attainer 276 (by decide +kernel) _ hm,by decide⟩
#print axioms attained
end ${ns}`);
writeFileSync(join(out,stem+".json"),JSON.stringify({parent,B,nodes:b.nodes.length,stats:b.stats,far:certs.size,growth:ne,residual:0,ordinary_bound:b.bound},null,2)+"\n");
console.log("Generated exact subtree plan; kernel certification pending.");
