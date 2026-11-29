#!/usr/bin/env node
// Raw34 D1=1RD C1=0LE E0=25, untrusted discovery; all certificates checked in Lean.
import {makeBuilder} from './select-whole-slices.mjs';
import {execFileSync} from 'node:child_process';
import {mkdirSync,writeFileSync,readFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import assert from 'node:assert/strict';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';

const out=resolve(process.argv[2]), far=resolve(process.argv[3]);
const a=Number(process.argv[4]),cap=300,B=2374;
assert.equal(a,25);
mkdirSync(out,{recursive:true});
const parent=[21,0,22,0,11,6,16,23,a,0,0,0];
const {build,choice}=makeBuilder(cap);
const b=build(parent,200000);
assert(b,'builder limit');assert(b.bound<B,'ordinary halt bound too large');
assert.deepEqual([b.nodes.length,b.rows.length],[66826,1356]);
const key=p=>p.join(',');
const pumpBytes=gunzipSync(Buffer.from(readFileSync(new URL('./c1zerole-pump-bank.json.gz.b64',import.meta.url),'utf8').trim(),'base64'));
assert.equal(createHash('sha256').update(pumpBytes).digest('hex'),'679412e32c9a484bdec3f9bdaca4a5cc32584cab3ff7fa0fa65a916f130c3232');
const autoPumps=JSON.parse(pumpBytes.toString('utf8'));assert.equal(autoPumps.length,48);
const supplement=gunzipSync(Buffer.from(readFileSync(new URL('./c1zerole-pump-supplement-76.json.gz.b64',import.meta.url),'utf8').trim(),'base64'));
assert.equal(createHash('sha256').update(supplement).digest('hex'),'fbb9496113344612c6a82b7dc2cdd1c00ea41ef8ab4a578e9133fb1ca5dfa12c');
const extra=JSON.parse(supplement.toString('utf8'));assert.equal(extra.length,76);
const pumps=new Map([...autoPumps,[[21,0,22,24,11,6,16,23,13,20,5,9],[220,5,["101001001001001",{"g":"001"},"111111",{"g":"1"}],[],[6,["L","0101001001001001001","","001","101",["111111",{"g":"1"}],[],11],63,["R","01101101101101101","1","101","001",[],["1111111",{"g":"1"}],3],17],86,14]],...extra].map(([p,c])=>[key(p),c]));
assert.equal(pumps.size,125);
const growth=new Map();
growth.set(key([21,18,22,0,11,6,16,23,25,14,17,11]),['ten','v17993']);
growth.set(key([21,18,22,0,11,6,16,23,25,14,23,11]),['ten','v18086']);
growth.set(key([21,4,22,0,11,6,16,23,25,18,17,8]),['ten','v18023']);
growth.set(key([21,16,22,0,11,6,16,23,25,18,17,8]),['ten','v18024']);
growth.set(key([21,23,22,0,11,6,16,23,25,18,17,8]),['ten','v18026']);
growth.set(key([21,4,22,0,11,6,16,23,25,18,23,8]),['ten','v18108']);
growth.set(key([21,16,22,0,11,6,16,23,25,18,23,8]),['ten','v18109']);
growth.set(key([21,23,22,0,11,6,16,23,25,18,23,8]),['ten','v18111']);
growth.set(key([21,23,22,0,11,6,16,23,25,18,14,8]),['ten','v17463']);
growth.set(key([21,23,22,0,11,6,16,23,25,18,20,8]),['ten','v17631']);
growth.set(key([21,0,22,7,11,6,16,23,25,2,25,15]),['growth18379']);
growth.set(key([21,18,22,0,11,6,16,23,25,4,8,14]),['growth17244']);
growth.set(key([21,2,22,0,11,6,16,23,25,25,19,14]),['side',176,206,false,6]);
const certs=new Map();
let pending=[];
for(const [i,p] of b.rows.entries()){
 const k=key(p);
 if(growth.has(k))certs.set(i,growth.get(k));
 else if(pumps.has(k))certs.set(i,['pump',pumps.get(k)]);
 else pending.push({i,p});
}
assert.equal(certs.size,19,'expected all 19 prior FAR5 misses covered');
let farCount=0;
for(const d of [4,5]){
 if(!pending.length)break;
 const input=pending.map(({i,p})=>[i,...p].join(' ')).join('\n')+'\n';
 const found=execFileSync(far,[String(d)],{input,encoding:'utf8',maxBuffer:64*1024*1024}).trim().split('\n').map(JSON.parse);
 assert.equal(found.length,pending.length);
 for(const c of found)if(c.d!==undefined){certs.set(c.id,['far',c]);farCount++;}
 pending=pending.filter(({i})=>!certs.has(i));
}
const late=makeBuilder(500).sim;
let lastCount=0;
for(const {i,p} of pending){
 const c=late(p);
 if(c[0]==="split" && p.filter(x=>x===0).length===1 && !p.includes(1) && c[2]+6<=B){
  certs.set(i,['last',c[1],c[2]]);lastCount++;
 } else if(c[0]==='side')certs.set(i,c);
}
pending=pending.filter(({i})=>!certs.has(i));
const report={parent,B,cap,lastCount,nodes:b.nodes.length,stats:b.stats,rows:b.rows.length,far:farCount,ordinary_bound:b.bound,unresolved:pending};
console.log(JSON.stringify(report));
if(pending.length){writeFileSync(join(out,'unresolved.json'),JSON.stringify(report,null,2)+'\n');throw Error('unresolved capped leaves: '+pending.length);}
let j=0;
for(let i=0;i<b.nodes.length;i++)if(b.nodes[i][0]==='cap')b.nodes[i]=certs.get(j++);
assert.equal(j,b.rows.length);

const stem='Raw34D1RDC1ZeroLEE0Code'+a,ns='BB6.Agent23'+stem;
const pre=`set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan`;
const write=(name,s)=>writeFileSync(join(out,name+'.lean'),s+'\n');
write(stem+'Core',`import Raw34CompactPlan
import Agent23C1ZeroLEE0Code25Ten
import Agent23C1ZeroLEGrowth18379
import Agent23C1ZeroLEGrowth17244
${pre}
namespace ${ns}
inductive ExtraCert where
  | base (c : CompactCert)
  | ten (v : BB6.Agent23C1ZeroLE.Code25Ten.V)
  | growth18379
  | growth17244
def extraCheck (B : Nat) (p : PartialMachine) : ExtraCert → Bool
  | .base c => compactCheck B p c
  | .ten v => sameTable p (BB6.Agent23C1ZeroLE.Code25Ten.p v)
  | .growth18379 => sameTable p BB6.Agent23C1ZeroLE.Growth18379.p
  | .growth17244 => sameTable p BB6.Agent23C1ZeroLE.Growth17244.p
theorem extraSound (B : Nat) (p : PartialMachine) (c : ExtraCert)
    (h : extraCheck B p c = true) : Cover (WeightedBound B) p := by
  cases c with
  | base c => exact compactCheck_sound B p c h
  | ten v =>
    have he : p = BB6.Agent23C1ZeroLE.Code25Ten.p v := sameTable_sound _ _ h
    rw [he]
    exact .leaf _ (fun m hm => weighted_of_never B m (BB6.Agent23C1ZeroLE.Code25Ten.never v m hm))
  | growth18379 =>
    have he : p = BB6.Agent23C1ZeroLE.Growth18379.p := sameTable_sound _ _ h
    rw [he]
    exact .leaf _ (fun m hm => weighted_of_never B m (BB6.Agent23C1ZeroLE.Growth18379.never m hm))
  | growth17244 =>
    have he : p = BB6.Agent23C1ZeroLE.Growth17244.p := sameTable_sound _ _ h
    rw [he]
    exact .leaf _ (fun m hm => weighted_of_never B m (BB6.Agent23C1ZeroLE.Growth17244.never m hm))
#print axioms extraSound
end ${ns}`);
const bits=s=>"["+[...s].map(b=>b==="1"?"true":"false").join(",")+"]";
function word(w){
 if(!w.length)return ".lit []";
 const pre=typeof w[0]==="string"?w[0]:"",rest=typeof w[0]==="string"?w.slice(1):w;
 return !rest.length?`.lit ${bits(pre)}`:`.periodic ${bits(pre)} ${bits(rest[0].g)} (${word(rest.slice(1))})`;
}
function pump(c){
 const [entry,q,l,r,actions,constant,coefficient]=c;
 return `⟨${entry},⟨${q},${word(l)},${word(r)}⟩,1,(${actions.map(op=>{
 if(typeof op==="number")return `List.replicate ${op} .step`;
 const [side,sourcePre,destPre,I,O,sourceTail,destTail,k]=op;
 const [lp,rp,L,R]=side==="L"?[sourcePre,destPre,sourceTail,destTail]:[destPre,sourcePre,destTail,sourceTail];
 assert(Number.isSafeInteger(k)&&k>0&&Array.isArray(L)&&Array.isArray(R), "invalid sweep witness tuple");
 return `[.${side==="L"?"left":"right"} ${bits(lp)} ${bits(rp)} ${bits(I)} ${bits(O)} (${word(L)}) (${word(R)}) ${k}]`;
 }).join(" ++ ")}),${coefficient},${constant}⟩`;
}
const arr=JSON.stringify,slot=s=>`(${s>>1},${!!(s&1)})`,base=c=>`.leaf (.base (${c}))`;
function emit([k,...a]){
 switch(k){
  case 'split':return `.split ${slot(a[0])} ${arr(a[1])}`;
  case 'halt':return base(`.basic (.halt ${a[0]})`);
  case 'side':return base(`.basic (.side ${a[0]} ${a[1]} ${a[2]} (${a[3]}))`);
  case 'closed':return base(`.basic (.closed ${a[0]} ${arr(a[1])})`);
  case 'last':return base(`.last ${slot(a[0])} ${a[1]}`);
  case 'far':{const c=a[0];return base(`.far ${c.d} ${c.reflect} ⟨0,${arr(c.dfa)},${arr(c.m0)},${arr(c.m1)},${c.z}⟩`);}
  case 'ten':return `.leaf (.ten .${a[0]})`;
  case 'growth18379':return '.leaf .growth18379';
  case 'growth17244':return '.leaf .growth17244';
  case 'pump':return base(`.pump ${pump(a[0])}`);
  
  default:throw Error(k);
 }
}
const MAX=250;
function leafDecl(childns,p,u,v){
 const fuel=p.filter(x=>!x).length+1;
 const nodes=b.nodes.slice(u,v).map(n=>n[0]==='split'?['split',n[1],n[2].map(k=>k-u)]:n);
 return `namespace ${childns}
open ${ns}
def codes : List Nat := ${arr(p)}
def parent : PartialMachine := table codes
def nodes : Array (PlanNode ExtraCert) := #[
${nodes.map(emit).join(',\n')}]
theorem checked : checkWith nodes [] (extraCheck ${B}) ${fuel} 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound ${B}) parent :=
  checkWith_sound nodes [] (extraCheck ${B}) (extraSound ${B})
    (by intro j row hj; simp at hj) ${fuel} 0 parent checked
#print axioms cover
end ${childns}`;
}
function emitTree(name,childns,p,u,v){
 if(v-u<=MAX){write(name,`import ${stem}Core\n${pre}\n${leafDecl(childns,p,u,v)}`);return;}
 const [kind,s,children]=b.nodes[u];assert.equal(kind,'split');assert.equal(children.length,25);
 const names=[],imports=new Set([stem+'Core']);
 let group=[],mass=0,groupNo=0;
 function flush(){if(!group.length)return;const g=name+'G'+groupNo++;write(g,`import ${stem}Core\n${pre}\n${group.join('\n')}`);imports.add(g);group=[];mass=0;}
 for(let i=0;i<25;i++){
  const q=p.slice();q[s]=choice[i];const name2=name+'C'+String(i).padStart(2,'0'),ns2=childns+'.C'+i;
  names.push(ns2);const lo=children[i],hi=children[i+1]??v;
  if(hi-lo>MAX){emitTree(name2,ns2,q,lo,hi);imports.add(name2);}
  else{if(mass+hi-lo>500||group.length>=15)flush();group.push(leafDecl(ns2,q,lo,hi));mass+=hi-lo;}
 }
 flush();
 write(name,`${[...imports].map(x=>'import '+x).join('\n')}
${pre}
namespace ${childns}
open ${ns}
def codes : List Nat := ${arr(p)}
def parent : PartialMachine := table codes
def rows : List (List Nat) := [${names.map(x=>x+'.codes').join(', ')}]
def nodes : Array (PlanNode ExtraCert) := #[
  .split ${slot(s)} ${arr(Array.from({length:25},(_,i)=>i+1))},
  ${Array.from({length:25},(_,i)=>'.residual '+i).join(',\n  ')}]
theorem checked : checkWith nodes rows (extraCheck ${B}) 2 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound ${B}) parent := by
  apply checkWith_sound nodes rows (extraCheck ${B}) (extraSound ${B}) _ 2 0 parent checked
  intro j row hj
  have hm := List.mem_of_getElem? hj
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with ${names.map(()=> 'rfl').join(' | ')}
${names.map(x=>'  · exact '+x+'.cover').join('\n')}
#print axioms cover
end ${childns}`);
}
emitTree(stem,ns,parent,0,b.nodes.length);
writeFileSync(join(out,stem+'.json'),JSON.stringify(report,null,2)+'\n');
