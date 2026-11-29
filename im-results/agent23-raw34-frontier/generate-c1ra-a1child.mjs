#!/usr/bin/env node
// Untrusted discovery; all leaves and splits are checked by Lean.
import {makeBuilder} from './select-whole-slices.mjs';
import {execFileSync} from 'node:child_process';
import {mkdirSync,writeFileSync,readFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import assert from 'node:assert/strict';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';

const out=resolve(process.argv[2]), far=resolve(process.argv[3]);
const a=Number(process.argv[4]),cap=Number(process.argv[5]||300),B=431;
assert([6,12,14,18,24].includes(a));
mkdirSync(out,{recursive:true});
const parent=[21,a,22,0,11,8,16,23,0,0,0,0];
const {build,choice}=makeBuilder(cap);
const b=build(parent,200000);
assert(b,'builder limit');assert(b.bound<B,'ordinary halt bound too large');
const key=p=>p.join(',');
const pumpBytes=gunzipSync(Buffer.from(readFileSync(new URL('./c1ra-growth-auto-bank.json.gz.b64',import.meta.url),'utf8'),'base64'));
assert.equal(createHash('sha256').update(pumpBytes).digest('hex'),'18ad7d0e4f95a9465e9a0cd343411c3b6b85205ba9f5b18367ec4f56799991db');
const autoPumps=JSON.parse(pumpBytes.toString('utf8'));assert.equal(autoPumps.length,42);
const pumps=new Map(autoPumps.map(([p,c])=>[key(p),c]));
const growth=new Map([
 [[21,6,22,0,11,8,16,23,19,18,2,10].join(','),'counter'],
 [[21,18,22,15,11,8,16,23,18,19,0,3].join(','),'unary'],
 [[21,12,22,18,11,8,16,23,14,19,3,0].join(','),'growth1'],
 [[21,12,22,0,11,8,16,23,18,19,4,2].join(','),'growth33']
]);
for(const [s,e,f] of [[false,6,7],[true,7,6]]){
 for(const [v,c] of [['lc',4],['oneLC',16],['oneRD',23]]){
  const p=[21,14,22,e,11,8,16,23,c,7,15,0];
  if(s){p[8]=15;p[9]=0;p[10]=c;p[11]=6;}
  growth.set(key(p),['m14',v,s]);
 }
}
const fixedSide=new Map([[[21,12,22,3,11,8,16,23,19,14,6,0].join(','),[73,304,true,-2]]]);
const certs=new Map();
let pending=[];
for(const [i,p] of b.rows.entries()){
 const k=key(p);
 if(growth.has(k))certs.set(i,Array.isArray(growth.get(k))?growth.get(k):[growth.get(k)]);
 else if(pumps.has(k))certs.set(i,['pump',pumps.get(k)]);
 else if(fixedSide.has(k))certs.set(i,['side',...fixedSide.get(k)]);
 else pending.push({i,p});
}
let farCount=0;
for(const d of [4,5,6]){
 if(!pending.length)break;
 const input=pending.map(({i,p})=>[i,...p].join(' ')).join('\n')+'\n';
 const found=execFileSync(far,[String(d)],{input,encoding:'utf8',maxBuffer:64*1024*1024}).trim().split('\n').map(JSON.parse);
 assert.equal(found.length,pending.length);
 for(const c of found)if(c.d!==undefined){certs.set(c.id,['far',c]);farCount++;}
 pending=pending.filter(({i})=>!certs.has(i));
}
const report={parent,B,cap,nodes:b.nodes.length,stats:b.stats,rows:b.rows.length,far:farCount,ordinary_bound:b.bound,unresolved:pending};
console.log(JSON.stringify(report));
if(pending.length){writeFileSync(join(out,'unresolved.json'),JSON.stringify(report,null,2)+'\n');throw Error('unresolved capped leaves: '+pending.length);}
let j=0;
for(let i=0;i<b.nodes.length;i++)if(b.nodes[i][0]==='cap')b.nodes[i]=certs.get(j++);
assert.equal(j,b.rows.length);

const stem='Raw34D1RDC1RAA1Code'+a,ns='BB6.Agent23'+stem;
const pre=`set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan`;
const write=(name,s)=>writeFileSync(join(out,name+'.lean'),s+'\n');
write(stem+'Core',`import Raw34CompactPlan
import Raw34D1RDC1RAGrowth
import Raw34D1RDC1RAM14
import Agent23C1RACounter
import Agent23C1RAUnary
${pre}
namespace ${ns}
inductive ExtraCert where
  | base (c : CompactCert)
  | growth1
  | growth33
  | counter
  | unary
  | m14 (v : BB6.Agent23Raw34C1RA.M14.Variant) (s : Bool)

def extraCheck (B : Nat) (p : PartialMachine) : ExtraCert → Bool
  | .base c => compactCheck B p c
  | .growth1 => sameTable p BB6.Agent23Raw34C1RA.M1.p
  | .growth33 => sameTable p BB6.Agent23Raw34C1RA.M33.p
  | .counter => sameTable p BB6.Agent23C1RA.Counter.p
  | .unary => sameTable p BB6.Agent23C1RA.Unary.p
  | .m14 v s => sameTable p (BB6.Agent23Raw34C1RA.M14.p v s)

theorem extraSound (B : Nat) (p : PartialMachine) (c : ExtraCert)
    (h : extraCheck B p c = true) : Cover (WeightedBound B) p := by
  cases c with
  | base c => exact compactCheck_sound B p c h
  | growth1 =>
    have he : p = BB6.Agent23Raw34C1RA.M1.p := sameTable_sound _ _ h
    rw [he]
    exact .leaf _ (fun m hm => weighted_of_never B m
      (BB6.Agent23Raw34C1RA.M1.never m hm))
  | growth33 =>
    have he : p = BB6.Agent23Raw34C1RA.M33.p := sameTable_sound _ _ h
    rw [he]
    exact .leaf _ (fun m hm => weighted_of_never B m
      (BB6.Agent23Raw34C1RA.M33.never m hm))
  | counter =>
    have he : p = BB6.Agent23C1RA.Counter.p := sameTable_sound _ _ h
    rw [he]
    exact .leaf _ (fun m hm => weighted_of_never B m (BB6.Agent23C1RA.Counter.never m hm))
  | unary =>
    have he : p = BB6.Agent23C1RA.Unary.p := sameTable_sound _ _ h
    rw [he]
    exact .leaf _ (fun m hm => weighted_of_never B m (BB6.Agent23C1RA.Unary.never m hm))
  | m14 v s =>
    have he : p = BB6.Agent23Raw34C1RA.M14.p v s := sameTable_sound _ _ h
    rw [he]
    exact .leaf _ (fun m hm => weighted_of_never B m
      (BB6.Agent23Raw34C1RA.M14.never v s m hm))
#print axioms extraSound
end ${ns}`);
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
const arr=JSON.stringify,slot=s=>`(${s>>1},${!!(s&1)})`,base=c=>`.leaf (.base (${c}))`;
function emit([k,...a]){
 switch(k){
  case 'split':return `.split ${slot(a[0])} ${arr(a[1])}`;
  case 'halt':return base(`.basic (.halt ${a[0]})`);
  case 'side':return base(`.basic (.side ${a[0]} ${a[1]} ${a[2]} (${a[3]}))`);
  case 'closed':return base(`.basic (.closed ${a[0]} ${arr(a[1])})`);
  case 'last':return base(`.last ${slot(a[0])} ${a[1]}`);
  case 'far':{const c=a[0];return base(`.far ${c.d} ${c.reflect} ⟨0,${arr(c.dfa)},${arr(c.m0)},${arr(c.m1)},${c.z}⟩`);}
  case 'm14':return `.leaf (.m14 .${a[0]} ${a[1]})`;
  case 'pump':return base(`.pump ${pump(a[0])}`);
  case 'counter':case 'unary':case 'growth1':case 'growth33':return `.leaf .${k}`;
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
