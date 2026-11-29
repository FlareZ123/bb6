// Generates the untrusted data and kernel-checkable Lean groups in this directory.
// Run node f368_packed302_generate.cjs; the proof checker, not this generator,
// is the authority for correctness.
const fs = require("node:fs");
const path = require("node:path");
function generatePacked302(){
  const memo=new Map();
  const pref=(a,b)=>b===null?null:a+b;
  function ev(p,w){
    if(w===null)return null;
    const key=p+":"+w;if(memo.has(key))return memo.get(key);
    let i=0,q=p,out="";
    if(p===0||p===2){
      let b=p===2;
      while(i<w.length&&"UV".includes(w[i])){
        if(w[i]==="U")out+=b?"U":"V";
        else if(b){out+="UV";b=false}else b=true;
        i++;
      }
      q=b?2:0;
    }else{while(i<w.length&&"UV".includes(w[i]))i++;out="V".repeat(i);}
    const x=w[i]??"Z",r=w.slice(i+1);let t;
    if(q===0)t=x==="Z"?"V":x==="B"?pref("V",ev(1,r)):x==="C"?"U"+r:"C"+r;
    else if(q===2){
      if(x==="Z")t="UB";
      else if(x==="B"||x==="b")t=pref("U"+x,ev(0,r));
      else{
        const a=ev(0,ev(1,r));
        if(a===null)t=null;
        else{
          const b=a.replace(/^U*/,""),n=a.length-b.length;
          if(!b||!"VBb".includes(b[0]))throw Error("add4");
          t="U".repeat(n+(b[0]==="B"?2:1))+({V:"B",B:"b",b:"V"}[b[0]])+b.slice(1);
        }
      }
    }else if(q===1)t=x==="Z"?"V":x==="B"?"VC"+r:x==="C"?ev(3,r):ev(2,r);
    else t=x==="Z"?"VVC":x==="B"?pref("V",ev(1,ev(2,r))):x==="b"?pref("V",ev(1,ev(1,r))):null;
    t=pref(out,t);memo.set(key,t);return t;
  }
  function split(w){if(w===null)throw Error("halt");const t=w.replace(/^[UV]*/,"");return [w.slice(0,w.length-t.length),t];}
  const states=[""],idx=new Map([["",0]]),rows=[],dist={};
  for(let i=0;i<states.length;i++){
    let s=states[i],row=[];
    for(let k=0;k<=302;k++){
      const [,t]=split(ev(0,s));
      if(!idx.has(t)){idx.set(t,states.length);states.push(t);}
      row.push(idx.get(t));
      if(k<302){
        const [v,u]=split(ev(2,s));
        if(!/^U+$/.test(v)||! /^[Bb]/.test(u)||k>0&&v!=="U")throw Error("pending shape");
        if(k===0)dist[v.length]=(dist[v.length]||0)+1;
        s=u;
      }
    }
    rows.push(row);
  }
  if(states.length!==457||rows.length!==457||dist[1]!==40||dist[2]!==416||dist[3]!==1)throw Error("closure mismatch");
  const hex=x=>"0x"+x.toString(16);
  function rw(s){
    const m=/^[UV]*/.exec(s)[0],n=m.length;
    let c=1n;for(const b of m)c=(c<<1n)|BigInt(b==="V");
    const run=`⟨${n}, ${hex(c)}⟩`;
    return n===s.length?`(.endRun ${run})`:`(.seg ${run} .${s[n]} ${rw(s.slice(n+1))})`;
  }
  function pack(row){let c=0n;for(let i=row.length-1;i>=0;i--)c=(c<<9n)|BigInt(row[i]);return hex(c);}
  const files={};
  files["F368Packed302Data.lean"]=`import F368RunPackedWitness
import F368IndexedRows
namespace F368.Grammar.RunPacked
open F368.IndexedRows
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Exact finite closure roster. The generator is untrusted: every edge
    is checked by the original-source sound packed evaluator. -/
def roster302 : Array RW := #[
${states.map(s=>"  "+rw(s)).join(",\n")}
]

def firstPendingOK (s : RW) : Bool :=
  match evalFast 128 .P s with
  | none => false
  | some t =>
    (t.prefix.len ≥ 1 && t.prefix.len ≤ 3) &&
    (t.prefix.code == 1 <<< t.prefix.len) &&
    match t.rest with
    | some (.B,_) => true
    | some (.b,_) => true
    | _ => false

def row302 (s : RW) (c : Nat) : Bool :=
  firstPendingOK s && checkWitness roster302 (unpack9 303 c) s

theorem roster302_root : RW.empty ∈ roster302.toList := by decide +kernel

theorem row302_safe {s : RW} {c : Nat} (h : row302 s c = true) :
    F368.BoundedExcursion.RowSafe roster302.toList packedRule 302 s := by
  simp only [row302,Bool.and_eq_true] at h
  have hs := checkWitness_sound h.2
  simpa only [unpack9_length] using hs

#print axioms roster302_root
#print axioms row302_safe
end F368.Grammar.RunPacked
`;
  // Lean's and/or require Boolean operands; use decide for the two bounds.
  files["F368Packed302Data.lean"]=files["F368Packed302Data.lean"].replace("(t.prefix.len ≥ 1 && t.prefix.len ≤ 3)","(decide (1 ≤ t.prefix.len) && decide (t.prefix.len ≤ 3))");
  const names=[];
  for(let j=0;j<rows.length;j+=16){
    const n=String(j/16).padStart(2,"0");names.push(n);
    files[`F368Packed302Group${n}.lean`]=`import F368Packed302Data
namespace F368.Grammar.RunPacked
open F368.IndexedRows
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows${n} : List Nat := [
${rows.slice(j,j+16).map(r=>"  "+pack(r)).join(",\n")}
]

theorem group${n}_checked : checkSlice roster302 row302 ${j} rows${n} = true := by
  decide +kernel

#print axioms group${n}_checked
end F368.Grammar.RunPacked
`;
  }
  let proof="";
  for(let i=0;i<names.length;i++){
    const n=names[i],offset=i*16;
    proof+=`  change (checkSlice roster302 row302 ${offset} rows${n} && checkChunks roster302 row302 (${offset}+rows${n}.length) [${names.slice(i+1).map(x=>"rows"+x).join(",")}]) = true\n  rw [group${n}_checked]\n  simp only [Bool.true_and]\n`;
  }
  // Last simplification closes the empty checkChunks by definitional equality.
  files["F368Packed302.lean"]=`${names.map(n=>`import F368Packed302Group${n}`).join("\n")}
namespace F368.Grammar.RunPacked
open F368.IndexedRows
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def chunks302 : List (List Nat) := [${names.map(x=>"rows"+x).join(",")}]

theorem chunks302_checked : checkChunks roster302 row302 0 chunks302 = true := by
${proof}  rfl

theorem chunks302_size : roster302.size = chunks302.flatten.length := by decide +kernel

theorem packed302_safe (s : RW) (hs : s ∈ roster302.toList) :
    F368.BoundedExcursion.RowSafe roster302.toList packedRule 302 s := by
  obtain ⟨c,hc⟩ := checkChunks_sound roster302 row302 chunks302 chunks302_checked chunks302_size s hs
  exact row302_safe hc

theorem packed302_first_pending (s : RW) (hs : s ∈ roster302.toList) :
    firstPendingOK s = true := by
  obtain ⟨c,hc⟩ := checkChunks_sound roster302 row302 chunks302 chunks302_checked chunks302_size s hs
  exact (Bool.and_eq_true.mp hc).1

#print axioms packed302_safe
#print axioms packed302_first_pending
end F368.Grammar.RunPacked
`;
  return {files,stats:{states:states.length,edges:states.length*303,firstPending:dist,groups:names.length,maxLength:Math.max(...states.map(x=>x.length))}};
}
const {files, stats}=generatePacked302();
for (const [name,content] of Object.entries(files)) fs.writeFileSync(path.join(__dirname,name),content);
console.log(stats);
