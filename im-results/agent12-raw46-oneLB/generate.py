"""Generate Raw46 C1=1LB canonical audit; every verdict needs Lean.
Usage: python generate.py OUTPUT_DIR
Uses the existing enumerate.cpp, FAR masks and sweep generator."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,sys,hashlib,subprocess
ROOT=Path(__file__).resolve().parent
O=Path(sys.argv[1]).resolve();O.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(ROOT.parent/"agent31-three-hole-tnf"))
from generate_four_hole import masks,slot,move
import generate_sweeps as one
sys.path.insert(0,str(ROOT.parent/"agent10-tnf-multipump"))
import multi
spec=json.loads((ROOT/"spec.json").read_text())
B=spec["bound"];CUT=spec["cut"];N=350
MOVES=[w+d+q for w,d,q in product("01","LR","ABCDEF")]
subprocess.run(["g++","-std=c++17","-O3",str(ROOT.parent/"agent2-tnf-raw99/enumerate.cpp"),"-o",str(O/"enumerate")],check=True)
subprocess.run([str(O/"enumerate"),spec["parent"]],cwd=O,check=True)
TREE=json.loads((O/"tree.json").read_text());opens=[]
def collect(t,cut):
    if t[0]=="open":opens.append(t[1])
    if t[0]=="split":
        for j,x in enumerate(t[3]):
            if j%6<=cut:collect(x,cut+(j%6==cut))
collect(TREE,CUT)
assert len(opens)==len(spec["index"])==len(set(opens))
assert hashlib.sha256(("\n".join(opens)+"\n").encode()).hexdigest()==spec["open_sha256"]
FAR={s:spec["bank"]["0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz".index(c)] for s,c in zip(opens,spec["index"])}
assert hashlib.sha256(spec["index"].encode()).hexdigest()==spec["index_sha256"]
HARD={s:i for i,s in enumerate(spec["pump_tables"])}
# Each seed is (entry time, state, occupied side, prefix, repeated block, suffix).
# The symbolic pump transfers an arbitrary number of copies of the block.
for s,i in HARD.items():
    p=one.parse(s)
    t,q,side,pre,block,suf=spec["pump_seeds"][i]
    w=multi.clean(multi.lit(pre)+multi.rep(block)+multi.lit(suf))
    v=multi.clean(multi.lit(pre+block)+multi.rep(block)+multi.lit(suf))
    st=multi.C(q,w if side=="L" else (),w if side=="R" else ())
    tg=multi.C(q,v if side=="L" else (),v if side=="R" else ())
    ans=multi.pump(p,st,tg,1000)
    assert ans is not None,s
    code,info=multi.generate(i,p,(t,st,tg,ans))
    ns=f"BB6.Agent12Raw46Pump{i}"
    code=code.replace(f"namespace M{i}",f"namespace {ns}").replace(f"end M{i}",f"end {ns}")
    header="import SweepPumping\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option linter.unusedVariables false\nopen BB6Coverage BB6Coverage.Agent31Pump\n"
    (O/f"Raw46Pump{i}.lean").write_text(header+code+"\n")
    print(i,info)
for f in ["Raw46NestedA.lean","Raw46Late.lean"]:
    (O/f).write_bytes((ROOT/f).read_bytes())
(O/"ZipCanonicalAudit.lean").write_bytes((ROOT.parent/"agent10-raw48-c1rb"/"ZipCanonicalAudit.lean").read_bytes())
NS="BB6.Agent12Raw46OneLB";mods={};count=0;stats=Counter()
def leaf(t):
    tag,*v=t;stats[tag]+=1
    if tag=="cycle":
        e,k,r,b=v;return f".cycle {e} {k} {str(r).lower()} ({b})"
    if tag=="last":
        n,s=v;return f".last {n} {slot(s)}"
    if tag=="open":
        s=v[0];a=FAR[s]
        if a=="-":
            if s==spec["nested"]:return ".proven BB6.Agent12Raw46Nested.table BB6.Agent12Raw46Nested.never"
            if s==spec["late_query"]["table"]:return ".last 2134 (5,false)"
            k=HARD[s];ns=f"BB6.Agent12Raw46Pump{k}"
            return f".proven {ns}.table {ns}.never"
        rev=int(a[0]);d,D,L,R,z=masks(one.parse(s),rev,[int(ch,36) for ch in a[1:]])
        return f".far {str(bool(rev)).lower()} {d} ⟨0,{D},{L},{R},{z}⟩"
    raise ValueError(t)
def size(t,cut):
    return 1+sum(size(x,cut+(j%6==cut)) for j,x in enumerate(t[3]) if j%6<=cut) if t[0]=="split" else 1
def build(t,cut):
    if t[0]!="split":return leaf(t)
    stats["split"]+=1;n,s,k=t[1:]
    return f".split {n} {slot(s)} (byMove [\n"+",\n".join(build(x,cut+(j%6==cut)) if j%6<=cut else ".last 0 (0,false)" for j,x in enumerate(k))+"])"
def expr(path):
    a="parent"
    for s,j in path:a=f"(refine {a} {slot(s)} (some {move(MOVES[j])}))"
    return a
HEAD=f"""set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NS}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent10CanonicalAudit
"""
def emit(name,imports,body):
    mods[name]=imports;(O/(name+".lean")).write_text("".join("import "+x+"\n" for x in imports)+HEAD+body+f"\nend {NS}\n")
base="Raw46OneLBBase"
emit(base,["ZipCanonicalAudit","Raw46NestedA","Raw46Late"]+[f"Raw46Pump{i}" for i in range(len(HARD))],"""def route : List PathEntry := (path.take 3) ++ [(5,(3,true),⟨false,false,2⟩),(6,(2,true),⟨true,false,1⟩)]
abbrev parent : PartialMachine := (pathEnd root 2 route).1
theorem parent_path : FirstHolePath parent 4 := by
  have h := pathOK_sound root 2 route FirstHolePath.root (by decide)
  exact h
theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_table : tableOK parent (fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | _,_ => none) = true := by decide
theorem parent_nohalt : weightedTNFNoAssignedHalt parent :=
  pathEnd_nohalt root 2 route firstOneCylinder_no_assigned_halt
theorem parent_support : TNFSupport parent 4 := by
  have h0 := firstOneCylinder_tnf_support
  have h1 := refine_support root (1,false) ⟨true,true,2⟩ 2 3 h0 (by decide) (by decide) (by decide)
  have h2 := refine_support _ (2,false) ⟨false,true,3⟩ 3 4 h1 (by decide) (by decide) (by decide)
  have h3 := refine_support _ (3,false) ⟨true,false,3⟩ 4 4 h2 (by decide) (by decide) (by decide)
  have h4 := refine_support _ (3,true) ⟨false,false,2⟩ 4 4 h3 (by decide) (by decide) (by decide)
  exact refine_support _ (2,true) ⟨true,false,1⟩ 4 4 h4 (by decide) (by decide) (by decide)
""")
def generate(t,cut,path):
    global count
    i=count;count+=1;name=f"Raw46OneLBNode{i:04}";tn=f"tree{i:04}";hn=f"checked{i:04}";pn=f"p{i:04}"
    n=size(t,cut);p=expr(path)
    if n<=N:
        body=f"abbrev {pn} : PartialMachine := {p}\n\ndef {tn} : Audit := {build(t,cut)}\n\ntheorem {hn} : canonicalCheck {B} {pn} {cut} {tn} = true := by decide\n"
        emit(name,[base],body);return name,tn,hn
    assert t[0]=="split";stats["split"]+=1;step,s,kids=t[1:];rs=[]
    for j,x in enumerate(kids):
        rs.append(generate(x,cut+(j%6==cut),path+[(s,j)]) if j%6<=cut else None)
    ts=[r[1] if r else "(.last 0 (0,false))" for r in rs]
    body=f"""abbrev {pn} : PartialMachine := {p}

def {tn} : Audit := .split {step} {slot(s)} (byMove [{",".join(ts)}])

theorem {hn} : canonicalCheck {B} {pn} {cut} {tn} = true := by
  apply canonicalSplitChecked
  · decide
  · intro mv hmv
    rcases mv with ⟨w,r,q⟩
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals cases w <;> cases r
"""
    for q,w,r in product(range(6),range(2),range(2)):
        x=rs[12*w+6*r+q]
        body+=f"    · exact {x[2]}\n" if x else f"    · change {q} ≤ {cut} at hmv; omega\n"
    emit(name,[x[0] for x in rs if x],body);return name,tn,hn
root,tn,hn=generate(TREE,CUT,[])
assert stats==Counter(spec["stats"]),(stats,spec["stats"])
out="Raw46OneLBData"
emit(out,[root],f"""noncomputable def certificate : WeightedTNFCertificate {B} parent 4 :=
  certifiedCanonical {B} parent 4 {tn} parent_root parent_nohalt parent_support (by decide) {hn}
theorem all_completions : ∀ m, compatible parent m → WeightedBound {B} m := certificate.sound
theorem cover : Cover (WeightedBound {B}) parent := certificate.toCover
#check parent
#check parent_table
#check all_completions
#check cover
#print axioms parent_table
#print axioms all_completions
#print axioms cover
""")
# Group dependency-ordered subtrees; each checked proposition is small.
nodes=[x for x in mods if x not in (base,out)];groups=[];chunk=[];bytes_so_far=0
for x in nodes:
    n=(O/(x+".lean")).stat().st_size
    if chunk and (bytes_so_far+n>50000 or len(chunk)>=32):
        groups.append(chunk);chunk=[];bytes_so_far=0
    chunk.append(x);bytes_so_far+=n
if chunk:groups.append(chunk)
mapto={x:f"Raw46OneLBGroup{i:03}" for i,g in enumerate(groups) for x in g};names={}
for i,g in enumerate(groups):
    name=f"Raw46OneLBGroup{i:03}"
    deps=sorted({base}|{mapto[y] for x in g for y in mods[x] if y!=base and mapto[y]!=name})
    names[name]=deps
    marker="open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent10CanonicalAudit\n"
    s="".join("import "+d+"\n" for d in deps)+HEAD
    for x in g:
        t=(O/(x+".lean")).read_text().split(marker,1)[1].rsplit("\nend "+NS,1)[0]
        s+=t+"\n"
    (O/(name+".lean")).write_text(s+"\nend "+NS+"\n")
    for x in g:(O/(x+".lean")).unlink()
(O/(out+".lean")).write_text((O/(out+".lean")).read_text().replace("import "+root,"import "+mapto[root]))
names[out]=[mapto[root]]
(O/"raw46-onelb-groups.json").write_text(json.dumps(names,indent=2))
print(stats,count,len(groups))
