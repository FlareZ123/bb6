#!/usr/bin/env python3
"""Generate exact literal-bound leaf proof adapters and chunked late-query proofs.
The finite simulator is untrusted: Lean checks every chunk and the unique hole.
All manual candidates are checked by their literal-bound source theorem; no unresolved row is installed as an axiom.
"""
import json,re,sys
from pathlib import Path
src=Path(sys.argv[1])
group=int(sys.argv[2])
data=json.loads(src.read_text())
assert data["counts"]==dict(nodes=1066513,open=36295,ngram=32121,runs=4070,hard=104)
rows=data["rows"]
assert [r["i"] for r in rows]==list(range(104))
assert len({r["table"] for r in rows})==104
assert all(len(r["table"])==36 and r["table"].count("---")==1 for r in rows)
manual={i:("Raw30OneREOneLACounter",f"BB6.Agent32Raw30OneREOneLACounter.R{i}","never") for i in [8,9,35,36,68,98,100]}
for i in [25,33,40,41,67,95,60]:
    mod=f"Raw30OneREOneLAR{i}"
    manual[i]=(mod,f"BB6.Agent32{mod}","safe" if i==33 else "never")
manual[39]=("R39Machine","BB6.Agent32R39Machine","never")
residual=set()
block=[r for r in rows if "certificate" in r]
late=[r for r in rows if r["query"] is not None]
assert len(block)==43 and len(late)==46
assert {r["i"] for r in rows if r["query"] is None and "certificate" not in r}==set(manual)|residual
assert set(manual).isdisjoint(residual)
def b(v):return str(bool(v)).lower()
def table(r):
    s=["def table : PartialMachine := fun (q,b) => match q.val,b with"]
    for i in range(12):
        v=r["table"][3*i:3*i+3]
        if v!="---":
            s.append(f"  | {i//2},{b(i%2)} => some (some ⟨{b(int(v[0]))},{b(v[1]=='R')},{ord(v[2])-65}⟩)")
    return s+["  | _,_ => none"]
def word(s):
    if len(s)<50:return "["+",".join(b(x=="1") for x in s)+"]"
    return "("+" ++ ".join("List.replicate "+str(len(v))+" "+b(v[0]=="1") for v in re.findall("0+|1+",s))+")"
def config(z):
    q,l,r=z
    return f"⟨{q},{word(l)},{word(r)}⟩"
def step(t,z):
    q,l,r=z
    v=t[6*q+3*int(l[0] if l else "0"):6*q+3*int(l[0] if l else "0")+3]
    assert v!="---"
    if v[1]=="R":return ord(v[2])-65,(r[:1] or "0")+v[0]+l[1:],r[1:]
    return ord(v[2])-65,l[1:],v[0]+r
def start(r,imports):
    ns=f"BB6.Agent32Raw30OneREOneLALeaf.R{r['i']}"
    return [*["import "+m for m in imports],
            "set_option maxHeartbeats 0","set_option maxRecDepth 100000",
            f"namespace {ns}","open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay",
            *table(r)]
def finish(r,s):
    ns=f"BB6.Agent32Raw30OneREOneLALeaf.R{r['i']}"
    mod=f"Raw30OneREOneLALeaf{r['i']}"
    s += ["theorem cover : Cover (WeightedBound 24000000) table := Cover.leaf table safe",
          "#print axioms cover",f"end {ns}"]
    Path(mod+".lean").write_text("\n".join(s)+"\n")
    return f"{r['table']} {mod} {ns} safe"
def manual_emit(r):
    mod,ns,kind=manual[r["i"]]
    s=start(r,[mod,"SparseBlankDelay"])
    s += [f"theorem eq_table : table = {ns}.table := by",
          "  funext s", "  rcases s with ⟨q,b⟩",
          "  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega",
          "  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl",
          "theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 24000000 m := by",
          "  rw [eq_table] at hm"]
    if kind=="safe":s += [f"  exact {ns}.safe m hm"]
    else:s += ["  intro k d hk hd",f"  have h := {ns}.never m hm (k+1)","  rw [hk.2] at h","  exact False.elim (Bool.noConfusion h)"]
    return finish(r,s)

def late_emit(r):
    s=start(r,["Raw30OneREOneLALateCore"]+(["PackedQuery"] if r["query"]>50000 else []))
    t=r["query"]
    if t>50000:
        from packed_query_emit import long_prefix
        j,z=long_prefix(r,s,step,word)
    else:
        t=r["query"]; z=(0,"","");j=0;elapsed=0
        s+=["def c0 : Z0 := ⟨0,[],[]⟩"]
        while elapsed<t:
            k=min(256,t-elapsed)
            for _ in range(k):z=step(r["table"],z)
            j+=1
            s += [f"def c{j} : Z0 := {config(z)}",
                  f"theorem part{j} : run0 table {k} c{j-1} = some c{j} := by rfl",
                  f"theorem prefix{j} : run0 table {elapsed+k} c0 = some c{j} := "+(f"part{j}" if j==1 else f"join0 prefix{j-1} part{j}")]
            elapsed+=k
    hole=(z[0],z[1][:1] or "0")
    assert r["table"][6*hole[0]+3*int(hole[1]):6*hole[0]+3*int(hole[1])+3]=="---"
    s += ["def hole : Slot := ("+str(hole[0])+","+b(hole[1]=="1")+")",
          "theorem rest : ∀ s : Slot, s ≠ hole → ∃ mv, table s = some (some mv) := by",
          "  intro s hs","  rcases s with ⟨q,b⟩",
          "  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega",
          "  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b",
          "  all_goals first | (exact False.elim (hs rfl)) | (exact ⟨_,rfl⟩)",
          "theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 24000000 m :=",
          f"  BB6.Agent32Raw30OneREOneLALateCore.safe_of_query table hole {t} c{j} prefix{j} rfl rest (by decide) rfl m hm"]
    return finish(r,s)
long=[r for r in late if r["query"]>50000]
short=[r for r in late if r["query"]<=50000]
assert len(long)==4 and len(short)==42
groups=[[i for i in manual if i not in (60,39)]]+[[r["i"]] for r in long]+[[r["i"] for r in short[i::6]] for i in range(6)]+[[60],[39]]
assert sorted(i for g in groups for i in g)==sorted(set(manual)|{r["i"] for r in late})
out=[]
for i in groups[group]:
    out.append(manual_emit(rows[i]) if i in manual else late_emit(rows[i]))
Path("expected.manifest").write_text("\n".join(out)+"\n")
