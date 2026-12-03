'use strict';
// One-hole exact recurrence generator. Opaque tail markers are never read.
function derive(p,seedStep,pre,P,suf,delta,name){
 function step(z){let a=z.l[0]||"0",b=z.r[0]||"0";if(a!=="0"&&a!=="1")return null;let v=p[2*z.q+Number(a)]-1;if(v<0||v===24)return null;let w=String(v>>1&1);if(v&1){if(b!=="0"&&b!=="1")return null;return {...z,q:v>>2,l:b+w+z.l.slice(1),r:z.r.slice(1)}}return {...z,q:v>>2,l:z.l.slice(1),r:w+z.r}}
 const seed={q:0,l:pre+"#"+suf,r:"",P};
 let literal={q:0,l:"",r:""};for(let i=0;i<seedStep;i++){literal=step(literal);if(!literal)throw Error("seed stops");}
 if(literal.q!==0||literal.l!==pre+suf||literal.r!=="")throw Error("seed mismatch "+JSON.stringify(literal));
 function sweep(z){let left=z.l.includes("#"),src=left?z.l:z.r,dst=left?z.r:z.l,[sp,ss]=src.split("#");for(let j=0;j<=Math.min(dst.length,30);j++){let dp=dst.slice(0,j),ds=dst.slice(j);let a={q:z.q,l:left?sp+z.P+"X":dp+"Y",r:left?dp+"Y":sp+z.P+"X"};for(let k=1;k<=500;k++){a=step(a);if(!a)break;let s=left?a.l:a.r,d=left?a.r:a.l;if(a.q===z.q&&s===sp+"X"&&d.startsWith(dp)&&d.endsWith("Y")&&/^[01]+$/.test(d.slice(j,-1))){let O=d.slice(j,-1);return {z:{q:z.q,l:left?sp+ss:dp+"#"+ds,r:left?dp+"#"+ds:sp+ss,P:O},left,sp,ss,dp,ds,k,I:z.P,O}}}}}
 let start=seed,z=seed,fix=0,ops=[],result=false;
 const goal={q:0,l:pre+P.repeat(delta)+"#"+suf,r:"",P};
 for(let t=0;t<10000;t++){if(t>0&&z.q===goal.q&&z.l===goal.l&&z.r===goal.r&&z.P===goal.P){if(fix)ops.push({type:"fixed",start,end:z,k:fix});result=true;break}let w=sweep(z);if(w){if(fix)ops.push({type:"fixed",start,end:z,k:fix});ops.push({type:"sweep",start:z,...w});z=w.z;start=z;fix=0}else{let a=step(z);if(!a)throw Error("opaque-boundary failure "+JSON.stringify(z));z=a;fix++}}
 if(!result)throw Error("no symbolic return");
 let cost=ops.reduce((a,o)=>a+(o.type==="fixed"?o.k:0),0),slope=ops.reduce((a,o)=>a+(o.type==="sweep"?o.k:0),0);
 const ls=s=>"["+Array.from(s,x=>x==="1"?"true":"false").join(",")+"]";
 const word=(s,P)=>s.includes("#")?s.split("#").map(ls).join(" ++ rep "+ls(P)+" n ++ "):ls(s);
 const cfg=z=>`⟨${z.q},${word(z.l,z.P)},${word(z.r,z.P)}⟩`;
 const s0=`import SweepPumping
import Box11BranchCore

namespace BB6.Agent48E2B20Growth
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent49Box6 BB6.Agent48Box11Branch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ${name}
def table : PartialMachine := fun (q,b) => match q.val,b with
${p.map((x,i)=>x===25?"":x===0?`  | ${i>>1},${i%2===1?"true":"false"} => some none`:`  | ${i>>1},${i%2===1?"true":"false"} => some (some ⟨${(x-1)&2?"true":"false"},${(x-1)&1?"true":"false"},${(x-1)>>2}⟩)`).filter(Boolean).join("\n")}
  | _,_ => none

def base (n : Nat) : Z0 := ${cfg(seed)}

theorem seed : run0 table ${seedStep} ⟨0,[],[]⟩ = some (base 0) := by rfl

/-- Each fixed segment touches no unknown repeated block; each variable
    sweep is justified by an exact arbitrary-tail computation. -/
theorem growthRaw (n : Nat) : run0 table (${cost}+${slope}*n) (base n) = some (base (n+${delta})) := by
`;
 let source=s0;const terms=[];
 for(let i=0;i<ops.length;i++){const o=ops[i],end=o.end||o.z,ct=o.type==="fixed"?String(o.k):`${o.k}*n`;terms.push(ct);
 source+=`  have h${i} : run0 table (${ct}) ${cfg(o.start)} =\n      some ${cfg(end)} := by\n`;
 if(o.type==="fixed")source+=`    simp only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] <;> rfl\n`;
 else {let args=o.left?[o.sp,o.dp,o.I,o.O]:[o.dp,o.sp,o.I,o.O],tails=o.left?[o.ss,o.ds]:[o.ds,o.ss];source+=`    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using\n      (${o.left?"sweepL":"sweepR"} table ${o.start.q} ${args.map(ls).join(" ")} ${o.k}\n        (by intro L R; rfl) n ${tails.map(ls).join(" ")})\n`}}
 let joint="h0";for(let i=1;i<ops.length;i++)joint=`(join0 ${joint} h${i})`;
 source+=`  have H := ${joint}\n  rw [show ${terms.join("+")}=${cost}+${slope}*n by omega] at H\n  simpa only [base,rep,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using H\n
theorem growth (n : Nat) : run0 table (${cost}+${slope}*(${delta}*n)) (base (${delta}*n)) =
    some (base (${delta}*(n+1))) := by
  rw [show ${delta}*(n+1)=${delta}*n+${delta} by omega]
  exact growthRaw (${delta}*n)

theorem table_eq : table = fromCodes #[${p.join(",")}] := by
  funext s; rcases s with ⟨q,b⟩
  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have hq := q.isLt; omega
  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem never (m : Machine) (hm : compatible (fromCodes #[${p.join(",")}]) m) : NeverHalts m := by
  rw [← table_eq] at hm
  exact never_of_growth table (fun n => base (${delta}*n)) ${seedStep}
    (fun n => ${cost}+${slope}*(${delta}*n)) seed (by intro n; omega) growth m hm

#print axioms growthRaw
#print axioms never
end ${name}
end BB6.Agent48E2B20Growth
`;
 return {source,seed,cost,slope,ops,goal,p,seedStep,delta,name};
}
const result=derive([8,10,11,20,17,13,11,9,2,22,4,25],959,"00011010110011010101011001101010101100110101","0101100110101","0",3,"D9");
if(process.argv.includes('--lean'))process.stdout.write(result.source);else console.log(JSON.stringify({seed:result.seed,cost:result.cost,slope:result.slope,goal:result.goal,ops:result.ops},null,2));
