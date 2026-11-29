#!/usr/bin/env node
// Untrusted discovery; every leaf and split is checked in Lean.
import {makeBuilder} from "./select-whole-slices.mjs";
import {execFileSync} from "node:child_process";
import {mkdirSync,writeFileSync,readFileSync} from "node:fs";
import {join,resolve} from "node:path";
import assert from "node:assert/strict";

const out=resolve(process.argv[2]), far=resolve(process.argv[3]), a=Number(process.argv[4]);
mkdirSync(out,{recursive:true});
const sizes={6:[16751,165,206,0],12:[9726,39,129,1],14:[22026,434,234,4],18:[32051,424,426,7],24:[14526,112,421,2]};
assert(a in sizes);
const parent=[21,0,22,a,11,9,16,23,0,0,0,0], B=431;
const {build,choice}=makeBuilder(500);
const b=build(parent,40000);
const [nn,nr,nb,ne]=sizes[a];
assert(b && b.nodes.length===nn && b.rows.length===nr && b.bound===nb);
const key=p=>p.join(",");
const pumps=new Map(JSON.parse(readFileSync(new URL("./c1rb-growth-witnesses.json",import.meta.url),"utf8")).map(([p,c])=>[key(p),c]));
const exception=key([21,23,22,12,11,9,16,23,18,7,0,2]);
const side=key([21,0,22,18,11,9,16,23,7,10,15,2]);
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
 b.nodes[i]=c?["far",c]:k===exception?["growth"]:k===side?["side",685,25,false,2]:["pump",pumps.get(k)];
 if(!c && k!==exception && k!==side)assert(pumps.has(k),k);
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
 case "halt":return `.leaf (.base (.basic (.halt ${a[0]})))`;
 case "side":return `.leaf (.base (.basic (.side ${a[0]} ${a[1]} ${a[2]} (${a[3]}))))`;
 case "closed":return `.leaf (.base (.basic (.closed ${a[0]} ${arr(a[1])})))`;
 case "last":return `.leaf (.base (.last ${slot(a[0])} ${a[1]}))`;
 case "far":{const c=a[0];return `.leaf (.base (.far ${c.d} ${c.reflect} ⟨0,${arr(c.dfa)},${arr(c.m0)},${arr(c.m1)},${c.z}⟩))`;}
 case "growth":return ".leaf .growth";
 case "pump":return `.leaf (.base (.pump ${pump(a[0])}))`;
 default:throw Error(k);
 }
}
const stem="Raw34D1RDC1RBB1_"+a, ns="BB6.Agent23"+stem;
const write=(name,s)=>writeFileSync(join(out,name+".lean"),s+"\n");
write(stem+"Core",`import Raw34CompactPlan
import Raw34TripleFLeftGrowth
${pre}
namespace ${ns}
inductive ExtraCert where
  | base (c : CompactCert)
  | growth

def extraCheck (B : Nat) (p : PartialMachine) : ExtraCert → Bool
  | .base c => compactCheck B p c
  | .growth => sameTable p BB6Coverage.Agent23TripleFLeft.p

theorem extraSound (B : Nat) (p : PartialMachine) (c : ExtraCert)
    (h : extraCheck B p c = true) : Cover (WeightedBound B) p := by
  cases c with
  | base c => exact compactCheck_sound B p c h
  | growth =>
    have he : p = BB6Coverage.Agent23TripleFLeft.p := sameTable_sound _ _ h
    rw [he]
    exact .leaf _ (fun m hm => weighted_of_never B m
      (BB6Coverage.Agent23TripleFLeft.never m hm))
#print axioms extraSound
end ${ns}`);
const MAX=250;
function leafDecl(childns,p,rootIndex,endIndex){
 const fuel=p.filter(x=>!x).length+1;
 const nodes=b.nodes.slice(rootIndex,endIndex).map(n=>n[0]==="split"?["split",n[1],n[2].map(k=>k-rootIndex)]:n);
 return `namespace ${childns}
open ${ns}
def codes : List Nat := ${arr(p)}
def parent : PartialMachine := table codes
def nodes : Array (PlanNode ExtraCert) := #[
${nodes.map(emit).join(",\n")}]
theorem checked : checkWith nodes [] (extraCheck ${B}) ${fuel} 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound ${B}) parent :=
  checkWith_sound nodes [] (extraCheck ${B}) (extraSound ${B})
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
open ${ns}
def codes : List Nat := ${arr(p)}
def parent : PartialMachine := table codes
def rows : List (List Nat) := [${names.map(x=>x.childns+".codes").join(", ")}]
def nodes : Array (PlanNode ExtraCert) := #[
  .split ${slot(s)} ${arr(Array.from({length:25},(_,i)=>i+1))},
  ${Array.from({length:25},(_,i)=>".residual "+i).join(",\n  ")}]
theorem checked : checkWith nodes rows (extraCheck ${B}) 2 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound ${B}) parent := by
  apply checkWith_sound nodes rows (extraCheck ${B}) (extraSound ${B}) _ 2 0 parent checked
  intro j row hj
  have hm := List.mem_of_getElem? hj
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with ${names.map(()=>"rfl").join(" | ")}
${names.map(x=>"  · exact "+x.childns+".cover").join("\n")}
#print axioms cover
end ${childns}`);
}
emitTree(stem,ns,parent,0,b.nodes.length);
writeFileSync(join(out,stem+".json"),JSON.stringify({parent,B,nodes:b.nodes.length,stats:b.stats,far:certs.size,growth:ne,residual:0,ordinary_bound:b.bound},null,2)+"\n");
console.log("Generated exact subtree plan; kernel certification pending.");
