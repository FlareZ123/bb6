#!/usr/bin/env node
// Raw34 D1=1RD C1=1RB, untrusted discovery; all certificates checked in Lean.
import {makeBuilder} from './select-whole-slices.mjs';
import {execFileSync} from 'node:child_process';
import {mkdirSync,writeFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import assert from 'node:assert/strict';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';

const out=resolve(process.argv[2]), far=resolve(process.argv[3]);
const a=Number(process.argv[4]),cap=300,B=431;
assert([2,6,12,14,18,24].includes(a));
mkdirSync(out,{recursive:true});
const parent=[21,0,22,a,11,21,16,23,0,0,0,0];
const {build,choice}=makeBuilder(cap);
const b=build(parent,200000);
assert(b,'builder limit');assert(b.bound<B,'ordinary halt bound too large');
const expected={2:[16326,204,81],6:[17976,218,126],12:[11151,101,88],14:[21976,444,102],18:[28201,714,173],24:[15526,262,128]};
assert.deepEqual([b.nodes.length,b.rows.length,b.bound],expected[a]);
const key=p=>p.join(',');
const pumpBytes=gunzipSync(Buffer.from('H4sIAAAAAAAC/+VZS5LjKBC9C2sWJEgYzRlmVVuF1nOIibp75wfxE0h2h7vkiK5wdZftFDxeZj6SZF1XCxqCtlZbDaDpndfWaWv0QxsN86ZX/EyvyoDCv/9X/6l/FBgw6hvfrupLaYUv/FbLx/gf/ii9bvSaNg0Gn/43fa6ySXwgWeJkMOuw0cADXPB4H665wAVi3sflNwJwigtfb8PlXsAFywVfIeOi71aiP4KiMb9pbMUDrkuclyYq3AWEdY1mCEHx3ATyKy0kG+6rEcM12V4tSMVxH2lcs+OoWGK7iGbil/W41jMOHjq8yTVhX4g5i2QvkYzkm3NY+O49uPZINhFYHxfCwWBhYNM5sD+Q+tml3VB2jCuH8nKERZBIl/ydkjTChbrk75SkIV/uLbh+W5JGuDxF4n3pOIYFcGs6joH5T0xH/ML/JTvLgyjwLQUTs8BSOZNzeISdB8b9zTPy2KCTl3rr2s3EV76WqANtW35CdArhhWfAUoDb94K1PkX8JVgQtA6jKcE1R7hcgOLuxNwGx55md6UQkwiLPzkjJB3mHHECZnf8Wj+jCJQunsTI966KFFPmiuo8Ug8JlDsIGjHn4OktkDN/kQXOvD6Wi5zatMQysyGtJKW1kidcmQnlkpOzYiaSEAL5oMjtuRsrC3nA3rjVugEswosmbhbN6QQA+aeBtxvF8K5RUkQupZAcgjhrCewqteQYMTFOsmmWql2raA7bTnJgRMAlRuyCquW185e+akg5CnEm6Qk5rtLjsFxISnAqzf3Fngk0LM8qdAIoOj2bItWGcePLcD4wFKkBOOZREQKqZmWKgLNONO6PgKPsyRrhOvVqrL+denktsIPsp970XOrNTzHo/iyDfGi5ZHB+C4HuFQIf1wQ+F4JJMRtx6BLoXg/BxzME+jeL/2sF5zCJl5cZLBXORIUb15smmY0YtFjwujKLudaCQ9vF0qbv+hyKfHVY3GVy/yOfFNLR0JhGSzsPWMKJD+F+4JqzxQAo3AMU6ABEhCKkc0IXQomf9r0/lHFTzZ8iD6pcMrxmwuHbbMrGxRD7E/J8oNKbY8I2bRUquOuSlpcxUQEepOKjH1MQ3lR8O2T5TZsless2J5/STMVd+CHRinOFU2CT4OIe4UQjbw2/qYagcZ0eVqTZiCE4FpuzujTv54rhUgA5c2ictUTaTCRafw6RJK1LarcSsWuVS7kWK4lsVApKLjOZzZmwrqU69ZFKfaL5CvXCDdIfC8uFTn/4O135mQTf/KSf6WzkMJ8nQ0pzBS3lsr8pBJcOMITEQhPuFJk+sJmEJnyiyAyJtAL4NpHpA5N+s1DpqNv4YSIzohOCDreKzAkwCoo7ReYMWrhTZGbJgvbqipPDSN9zalqJRRA+k8sSfbGP1TuAl42sFHxizsWXrvtsR7DUXrPjNtuo03asWGMnzXf7bY157rr5WBV/tfQPppAZQt1AOZkmz0IRH4o6dMgHSfAJIX06qgNeXN7Up6LqFEPR1a7vh2wHX2xnGY6uTwQoJ9G4l/UB9uDFfwpoVvof9Ul1N8uwrOxaoJNb5xEqvkvSq5/w7SEn2545D+87+0MTYPUDKT5dd6PoBmc9BJ+igfvs1tQ6Y5tCX26iA/csJ+GEr9QqnumC4ODheIgrbx5s224qmjr1lYYVYTG6vZhr4bFCL6OSJrFtujKYJs42KuIsLoLLBbX7b7R23BU7x8pEPjjp420dDNsnYXT11Byb4+6fOK1OzceKId9UtQnWwWqFVx8vfmpSU2qs0wlPRV1jYy/qK5n0OE1ZKTVlJvTnQE4vgSy9bgYYPzBAe3TuDZ6FgTjpsXRuw6x+7j6swgfDCzEpIeiCfdu2X5u6G+EPJwAA','base64'));
assert.equal(createHash('sha256').update(pumpBytes).digest('hex'),'b555882a358c48ed2dc3ad583fdd7246f6350706353a6fc98a945ec2d299fa9c');
const autoPumps=JSON.parse(pumpBytes.toString('utf8'));assert.equal(autoPumps.length,58);
const pumps=new Map(autoPumps.map(([p,c])=>[key(p),c]));
const growth=new Map([
 [[21,6,22,14,11,21,16,23,19,0,8,7].join(','),'a'],
 [[21,0,22,18,11,21,16,23,19,6,8,7].join(','),'b'],
 [[21,0,22,18,11,21,16,23,8,7,18,6].join(','),'c'],
 [[21,7,22,14,11,21,16,23,8,6,18,0].join(','),'d']
]);
const side=new Map([
 [[21,15,22,12,11,21,16,23,18,7,2,0].join(','),[0,318,false,9]],
 [[21,0,22,12,11,21,16,23,19,20,7,3].join(','),[41,571,true,-2]]
]);
const fixedFar=new Map([[[21,20,22,6,11,21,16,23,0,19,2,6].join(','),{"d":6,"reflect":false,"dfa":[0,1,2,3,2,2,4,1,2,5,2,2],"m0":[128,256,8,512,68719476736,1048576,524288,1048576,32768,1048576,68719476736,524288,8192,16384,32768,77444727040,68719476736,24832,128,256,134217728,68719476736,68719476736,128,2147483648,4294967296,32768,8589934592,68719476736,1048576,8192,16384,32768,134217728,68719476736,8192,68719476736],"m1":[64,68719476736,128,512,128,68719476736,262144,1048576,524288,2097152,68719476736,1048576,4096,77444727040,8192,32768,77445259648,77444727040,64,68719476736,128,512,128,68719476736,1073741824,68719476736,2147483648,8589934592,1048576,68719476736,4096,134217728,8192,32768,68719476736,134217728,68719476736],"z":128168230226}]]);
const certs=new Map();
let pending=[];
for(const [i,p] of b.rows.entries()){
 const k=key(p);
 if(growth.has(k))certs.set(i,['counter',growth.get(k)]);
 else if(pumps.has(k))certs.set(i,['pump',pumps.get(k)]);
 else if(side.has(k))certs.set(i,['side',...side.get(k)]);
 else if(fixedFar.has(k))certs.set(i,['far',fixedFar.get(k)]);
 else pending.push({i,p});
}
let farCount=0;
for(const d of [4,5]){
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

const stem='Raw34D1RDC1OneRBB1Code'+a,ns='BB6.Agent23'+stem;
const pre=`set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan`;
const write=(name,s)=>writeFileSync(join(out,name+'.lean'),s+'\n');
write(stem+'Core',`import Raw34CompactPlan
import Agent23C1OneRBCounter
${pre}
namespace ${ns}
inductive ExtraCert where
  | base (c : CompactCert)
  | counter (v : BB6.Agent23C1OneRB.Counter.Variant)
def extraCheck (B : Nat) (p : PartialMachine) : ExtraCert → Bool
  | .base c => compactCheck B p c
  | .counter v => sameTable p (BB6.Agent23C1OneRB.Counter.p v)
theorem extraSound (B : Nat) (p : PartialMachine) (c : ExtraCert)
    (h : extraCheck B p c = true) : Cover (WeightedBound B) p := by
  cases c with
  | base c => exact compactCheck_sound B p c h
  | counter v =>
    have he : p = BB6.Agent23C1OneRB.Counter.p v := sameTable_sound _ _ h
    rw [he]
    exact .leaf _ (fun m hm => weighted_of_never B m (BB6.Agent23C1OneRB.Counter.never v m hm))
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
  case 'counter':return `.leaf (.counter .${a[0]})`;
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
