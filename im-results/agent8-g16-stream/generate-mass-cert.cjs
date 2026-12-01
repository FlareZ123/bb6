// Generate exact virgin mass-word periodic certificates. All data are
// untrusted hints; generated Lean checks each seed and cycle by decide.
const fs=require("node:fs");
const path=require("node:path");
const outdir=process.argv[2]||".";
const depth=Number(process.argv[3]||32),reuse=Number(process.argv[4]||0);
if(reuse!==0&&reuse!==32)throw Error("reuse accepted depth32 or zero");
if(reuse>=depth)throw Error("reuse must precede depth");
fs.mkdirSync(outdir,{recursive:true});
if(!Number.isInteger(depth)||depth<1||depth>100)throw Error("depth");
function run(x,a,w){
  const out=[];
  for(const u of w){
    const z=x+u,e=z%2n,y=(z-2n+5n*e)/2n;
    a+=z-y;x=y;
    if(e===0n){out.push(a);a=0n;}
  }
  return {x,a,out};
}
const fmt=x=>"["+x.join(",")+"]";
function tower(D){
  let p=[25n,18n,75n],q=[64n],rows=[];
  for(let d=0;d<D;d++){
    const t=run(0n,0n,p),seen=new Map(),outputs=[];
    let x=t.x,a=t.a,found=false;
    for(let j=0;j<20;j++){
      const key=x+","+a;
      if(seen.has(key)){
        const s=seen.get(key),c=j-s;
        const v=t.out.concat(...outputs.slice(0,s)),w=[].concat(...outputs.slice(s));
        const A=p.concat(...Array(s).fill(q)),C=[].concat(...Array(c).fill(q));
        if(!p.length||p[0]===6n||!w.length)throw Error("unsupported gate/silent period at "+d);
        rows.push({d,p,q,s,c,x,a,v,w,A,C});p=v;q=w;found=true;break;
      }
      seen.set(key,j);const z=run(x,a,q);outputs.push(z.out);x=z.x;a=z.a;
    }
    if(!found)throw Error("cycle cap at "+d);
  }
  return rows;
}
function count(rows,k,detail=false){
  let n=k+3n,res=[];
  for(const r of rows){
    const n0=n,short=n<=BigInt(r.A.length);
    let m=0n,rem,tail,rs;
    if(short){rem=r.A.slice(0,Number(n));tail=r.A.slice(Number(n));rs=run(0n,0n,rem);n=BigInt(rs.out.length);}
    else{
      const off=n-BigInt(r.A.length);m=off/BigInt(r.C.length);
      const z=Number(off%BigInt(r.C.length));rem=r.C.slice(0,z);tail=r.C.slice(z);rs=run(r.x,r.a,rem);
      n=BigInt(r.v.length)+m*BigInt(r.w.length)+BigInt(rs.out.length);
    }
    if(detail)res.push({r,n0,n,short,m,rem,tail,rs});
  }
  return detail?res:n;
}
const rows=tower(depth);
let cuts=[12,24,32].filter(x=>x<depth&&x>reuse);cuts.push(depth);
let lo=reuse,prev=reuse?"G16MassDepth"+reuse:"G16MassPeriodicCert";
for(const hi of cuts){
  const name="G16MassDepth"+hi;
  let s=`import ${prev}

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace G16MassDepth
open G16MassPeriodicCert G16MassRoot

`;
  if(lo===0)s+="def p0 : List Nat := [25,18,75]\ndef q0 : List Nat := [64]\n";
  for(let i=lo;i<hi;i++){
    const r=rows[i];
    s+=`def p${i+1} : List Nat := ${fmt(r.v)}
def q${i+1} : List Nat := ${fmt(r.w)}
theorem seed${i} : G16MassWords.run 0 0 (p${i}++repeatWord q${i} ${r.s})=(${r.x},${r.a},p${i+1}) := by decide
theorem cycle${i} : G16MassWords.run ${r.x} ${r.a} (repeatWord q${i} ${r.c})=(${r.x},${r.a},q${i+1}) := by decide
theorem step${i} {d : Nat} (h : DepthCert d p${i+1} q${i+1}) : DepthCert (d+1) p${i} q${i} :=
  @DepthCert.cons d p${i} q${i} p${i+1} q${i+1} ${r.s} ${r.c} ${r.x} ${r.a} ${r.p[0]} (by decide) (by decide) (by decide) seed${i} cycle${i} h

`;
  }
  s+=`theorem cert${hi} : DepthCert ${hi} p0 q0 :=
  ${Array.from({length:hi},(_,i)=>"step"+i+" (").join("")}DepthCert.zero p${hi} q${hi}${")".repeat(hi)}

theorem root_safe_depth${hi} : ∀ k,sixAvoid ${hi} (rootPrefix k) :=
  cert_root_safe ${hi} cert${hi}

#print axioms root_safe_depth${hi}
end G16MassDepth
`;
  fs.writeFileSync(path.join(outdir,name+".lean"),s);lo=hi;prev=name;
}
let k=0n,h=1n;
if(count(rows,k)!==0n)throw Error("root initial prefix not empty at depth");
while(count(rows,h)===0n)h*=2n;
while(h-k>1n){const m=(h+k)/2n;if(count(rows,m)===0n)k=m;else h=m;}
const ntime=15n+8n*k,detail=count(rows,k,true);
let s=`import G16MassDepth${depth}
import G16MassLengthCert

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace G16MassHorizon
open G16MassWords G16MassBridge G16MassRoot G16MassPeriodicCert G16MassLengthCert G16MassDepth

`;
for(const z of detail){
  const {r,n0,n,short,m,rem,tail,rs}=z,i=r.d;
  s+=`def rem${i} : List Nat := ${fmt(rem)}
def out${i} : List Nat := ${fmt(rs.out)}
theorem rem_run${i} : G16MassWords.run ${short?0:r.x} ${short?0:r.a} rem${i}=(${rs.x},${rs.a},out${i}) := by decide
theorem rem_pref${i} : Pref rem${i} (${short?"p"+i+"++repeatWord q"+i+" "+r.s:"repeatWord q"+i+" "+r.c}) := ⟨${fmt(tail)},by decide⟩
theorem bound${i} (w : List Nat) (hw : Represents p${i} q${i} w) (hl : w.length≤${n0}) : (massNext w).length≤${n} := by
`;
  if(short)s+=`  have he : rem${i}.length=${n0} := by decide
  have ho : out${i}.length=${n} := by decide
  have h := short_length_bound rem_pref${i} rem_run${i} hw (by rw [he]; exact hl)
  rw [ho] at h
  exact h

`;
  else s+=`  have he : p${i}.length+${r.s}*q${i}.length+${m}*(${r.c}*q${i}.length)+rem${i}.length=${n0} := by decide
  have ho : p${i+1}.length+${m}*q${i+1}.length+out${i}.length=${n} := by decide
  have h := output_length_bound (m:=${m}) seed${i} cycle${i} rem_run${i} rem_pref${i} hw (by rw [he]; exact hl)
  rw [ho] at h
  exact h

`;
}
for(let i=depth-1;i>=0;i--){
  s+=`theorem finish${i} (w : List Nat) (hw : Represents p${i} q${i} w) (hl : w.length≤${detail[i].n0}) : iter ${depth-i} w=[] := by
  have h := bound${i} w hw hl
`;
  if(i===depth-1)s+=`  have he : (massNext w).length=0 := by omega
  cases hh : massNext w with
  | nil => simp [iter,hh]
  | cons u us => simp [hh] at he

`;
  else s+=`  have hr := lift_rep (by decide : 0<${rows[i].c}) seed${i} cycle${i} hw
  exact finish${i+1} (massNext w) hr h

`;
}
s+=`theorem root_length (k : Nat) : (rootPrefix k).length=3+k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rootPrefix,List.length_append,ih,Nat.add_assoc]

/-- A symbolic periodic certificate, not an expansion of the source rows. -/
theorem source_safe_${ntime} : prefixSafe ${ntime} := by
  have h := root_prefixSafe_of_empty ${k} ${depth}
    (root_safe_depth${depth} ${k})
    (finish0 (rootPrefix ${k}) (root_repr ${k}) (by rw [root_length]; decide))
  exact h

#print axioms source_safe_${ntime}
end G16MassHorizon
`;
fs.writeFileSync(path.join(outdir,reuse?"G16MassHorizon"+depth+".lean":"G16MassHorizon.lean"),s);
console.log(JSON.stringify({depth,k:k.toString(),sourceRows:ntime.toString(),counts:detail.map(z=>[z.n0.toString(),z.n.toString()])}));
