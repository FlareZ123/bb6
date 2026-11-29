#!/usr/bin/env node
// Untrusted discovery; every leaf and split is checked in Lean.
import {makeBuilder} from "./select-whole-slices.mjs";
import {execFileSync} from "node:child_process";
import {mkdirSync,writeFileSync,readFileSync} from "node:fs";
import {join,resolve} from "node:path";
import assert from "node:assert/strict";
import {gunzipSync} from "node:zlib";
import {createHash} from "node:crypto";

const out=resolve(process.argv[2]), far=resolve(process.argv[3]), a=Number(process.argv[4]), cap=Number(process.argv[5]||300);
mkdirSync(out,{recursive:true});
assert([2,6,8,12,14,18,24].includes(a), 'unsupported B1 code '+a);
const parent=[21,0,22,a,11,15,16,23,0,0,0,0], B=[6,18].includes(a)?2000:431;
const {build,choice}=makeBuilder(cap);
// A bounded exact query is an untrusted proposed split/last/halt; Lean checks it.
function lateQuery(p){
 if(![6,18].includes(a))return null;
 const holes=p.filter(x=>!x).length;
 if(holes!==1&&!(a===6&&holes===2&&p[1]===0&&p[11]===0&&p[8]===7&&((p[9]===4&&p[10]===9)||(p[9]===16&&p[10]===22))))return null;
 let q=0,h=0,ones=new Set();
 for(let t=0;t<=B-10;t++){
  const slot=2*q+Number(ones.has(h)),code=p[slot];
  if(!code)return ["split",slot,t];
  if(code===1)return ["halt",t];
  const c=code-2;
  if(c>=12)ones.add(h);else ones.delete(h);
  h+=c%12>=6?1:-1;q=c%6;
 }
 return null;
}
const b=build(parent,200000,lateQuery);
if(!b) throw new Error('builder exceeded 200000 nodes');
const nr=b.rows.length;
assert(b.bound < B, 'finite halt bound exceeds weighted bound');
console.log(JSON.stringify({b1:a,cap,nodes:b.nodes.length,rows:nr,bound:b.bound,stats:b.stats}));
const key=p=>p.join(",");
function trace(codes,maxSteps=1200){
 let q=0,h=0,ones=new Set(),hist=[];
 for(let t=0;t<maxSteps;t++){
  const b=ones.has(h)?1:0,code=codes[2*q+b];
  if(!code||code===1)return null;
  const c=code-2,w=c>=12?1:0,right=c%12>=6,next=c%6;
  hist.push({q,h,ones:new Set(ones)});
  if(w)ones.add(h);else ones.delete(h);
  h+=right?1:-1;q=next;
 }
 return hist;
}
function sideWitness(hist,entryLimit=600,periodLimit=300){
 const max=Math.min(hist.length,entryLimit);
 for(let entry=0;entry<max;entry++){
  const a=hist[entry]; let minHead=a.h,maxHead=a.h;
  for(let j=entry+1;j<Math.min(hist.length,entry+periodLimit+1);j++){
   minHead=Math.min(minHead,hist[j-1].h);maxHead=Math.max(maxHead,hist[j-1].h);
   const b=hist[j],delta=b.h-a.h;
   if(a.q!==b.q)continue;
   for(const right of [true,false]){
    if(right?delta<0:delta>0)continue;
    const boundary=right?minHead:maxHead;
    if([...a.ones].some(x=>(right?x>=boundary:x<=boundary)&&!b.ones.has(x+delta)))continue;
    if([...b.ones].some(y=>(right?y-delta>=boundary:y-delta<=boundary)&&!a.ones.has(y-delta)))continue;
    return {entry,period:j-entry,right,boundary};
   }
  }
 }
 return null;
}
const pumpBytes=gunzipSync(Buffer.from(readFileSync(new URL("./c1lb-growth-auto-bank.json.gz.b64",import.meta.url),"utf8"),"base64"));
assert.equal(createHash("sha256").update(pumpBytes).digest("hex"),"a8e7db47d7aa2d094ac95c0c6b7f9a398336747adc24939b9b87fd44381434a4");
const autoPumps=JSON.parse(pumpBytes.toString("utf8"));
assert.equal(autoPumps.length,175);
const pumps=new Map(autoPumps.map(([p,c])=>[key(p),c]));
const nested=new Map([
 [[21,3,22,18,11,15,16,23,7,8,0,14],"code18Growth",false],
 [[21,0,22,6,11,15,16,23,2,19,23,19],"mirrorDefect",false],
 [[21,0,22,6,11,15,16,23,14,7,25,11],"rightDefect",false],
 [[21,14,22,18,11,15,16,23,0,19,3,2],"l",false],
 [[21,20,22,18,11,15,16,23,0,7,18,2],"j",false],
 [[21,20,22,18,11,15,16,23,0,7,19,2],"k",false],
 [[21,6,22,8,11,15,16,23,14,7,3,0],"a",false],
 [[21,6,22,8,11,15,16,23,14,7,18,0],"b",false],
 [[21,6,22,8,11,15,16,23,19,0,14,7],"c",false],
 [[21,7,22,8,11,15,16,23,3,0,14,6],"a",true],
 [[21,7,22,8,11,15,16,23,19,0,14,6],"b",true],
 [[21,7,22,8,11,15,16,23,14,6,18,0],"c",true],
 [[21,18,22,14,11,15,16,23,7,4,3,0],"d",false],
 [[21,18,22,14,11,15,16,23,19,4,3,0],"e",false],
 [[21,19,22,14,11,15,16,23,3,0,6,4],"d",true],
 [[21,19,22,14,11,15,16,23,3,0,18,4],"e",true],
 [[21,0,22,6,11,15,16,23,2,13,19,4],"f",false],
 [[21,0,22,18,11,15,16,23,2,19,6,4],"g",false],
 [[21,0,22,18,11,15,16,23,7,19,20,4],"h",false],
 [[21,2,22,18,11,15,16,23,20,19,0,4],"i",false]
].map(([p,k,s])=>[key(p),[k,s]]));
let pending=b.rows.map((p,i)=>({p,i})),certs=new Map();
for(const limit of [4,5,6]){
 if(!pending.length)break;
 const input=pending.map(({p,i})=>[i,...p].join(" ")).join("\n")+"\n";
 const found=execFileSync(far,[String(limit)],{input,encoding:"utf8",maxBuffer:32*1024*1024}).trim().split("\n").map(JSON.parse);
 assert.equal(found.length,pending.length);
 for(const c of found)if(c.d!==undefined)certs.set(c.id,c);
 pending=pending.filter(({i})=>!certs.has(i));
}
const sideCerts=new Map();
for(const {p,i} of pending){
 const hist=trace(p,1200);
 if(!hist)continue;
 const w=sideWitness(hist,600,300);
 if(w)sideCerts.set(i,w);
}
pending=pending.filter(({i,p})=>!sideCerts.has(i)&&!pumps.has(key(p))&&!nested.has(key(p)));
if(pending.length){
  writeFileSync(join(out,"unresolved.json"),JSON.stringify({parent,B,nodes:b.nodes.length,rows:nr,far:certs.size,side:sideCerts.size,unresolved:pending},null,2)+"\n");
  console.log("UNRESOLVED_ROWS "+JSON.stringify(pending));
  throw new Error("unresolved capped leaves: "+pending.length);
}
let j=0;
for(let i=0;i<b.nodes.length;i++)if(b.nodes[i][0]==="cap"){
 const p=b.rows[j],c=certs.get(j),w=sideCerts.get(j++),k=key(p);
 b.nodes[i]=c?["far",c]:w?["side",w.entry,w.period,w.right,w.boundary]:nested.has(k)?["nested",...nested.get(k)]:["pump",pumps.get(k)];
 if(!c&&!w)assert(pumps.has(k)||nested.has(k),k);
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
 const [side,lp,rp,I,O,L,R,k]=op;
 assert(Number.isSafeInteger(k)&&k>0&&Array.isArray(L)&&Array.isArray(R), "invalid sweep witness tuple");
 return `[.${side==="L"?"left":"right"} ${bits(lp)} ${bits(rp)} ${bits(I)} ${bits(O)} (${word(L)}) (${word(R)}) ${k}]`;
 }).join(" ++ ")}),${a},${b}⟩`;
}
const pre=`set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan BB6.Agent23C1LBExtra
`;
const arr=JSON.stringify;
const slot=s=>`(${s>>1},${!!(s&1)})`;
const base=c=>`.leaf (.base (${c}))`;
function emit(n){
 const [k,...a]=n;
 switch(k){
 case "split":return `.split ${slot(a[0])} ${arr(a[1])}`;
 case "halt":return base(`.basic (.halt ${a[0]})`);
 case "side":return base(`.basic (.side ${a[0]} ${a[1]} ${a[2]} (${a[3]}))`);
 case "closed":return base(`.basic (.closed ${a[0]} ${arr(a[1])})`);
 case "last":return base(`.last ${slot(a[0])} ${a[1]}`);
 case "far":{const c=a[0];return base(`.far ${c.d} ${c.reflect} ⟨0,${arr(c.dfa)},${arr(c.m0)},${arr(c.m1)},${c.z}⟩`);}
  case "pump":return base(`.pump ${pump(a[0])}`);
 case "nested":return `.leaf (.nested .${a[0]} ${a[1]})`;
 default:throw Error(k);
 }
}
const stem="Raw34D1RDC1LBB1Code"+a, ns="BB6.Agent23"+stem;
const write=(name,s)=>writeFileSync(join(out,name+".lean"),s+"\n");
write(stem+"Core",`import Agent23C1LBExtra\n${pre}`);
const MAX=250;
function leafDecl(childns,p,rootIndex,endIndex){
 const fuel=p.filter(x=>!x).length+1;
 const nodes=b.nodes.slice(rootIndex,endIndex).map(n=>n[0]==="split"?["split",n[1],n[2].map(k=>k-rootIndex)]:n);
 return `namespace ${childns}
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
writeFileSync(join(out,stem+".json"),JSON.stringify({parent,B,nodes:b.nodes.length,stats:b.stats,far:certs.size,side:sideCerts.size,growth:nr-certs.size-sideCerts.size,unresolved:0,ordinary_bound:b.bound,cap},null,2)+"\n");
console.log("Generated exact subtree plan; kernel certification pending.");
