"""Exact 136 successor from selected-root-accepted Extra parent artifacts."""
import hashlib,json,pathlib,re,sys
root=pathlib.Path(sys.argv[1])
ids=json.loads(sys.argv[2])
run=sys.argv[3]
prior_module=sys.argv[5] if len(sys.argv)>5 else "Raw11Extra24_40_41_52After140"
prior_ns=sys.argv[6] if len(sys.argv)>6 else "BB6.Agent44Raw11Extra24_40_41_52After140"
prior_count=int(sys.argv[7]) if len(sys.argv)>7 else 136
target_ns=sys.argv[8] if len(sys.argv)>8 else "BB6.Agent44Raw11AdditionalAfter136"
prior_cover=sys.argv[9] if len(sys.argv)>9 else prior_ns+".raw11_cover_from_136"
assert prior_count>=len(ids)
route=json.loads(pathlib.Path("im-results/agent47-raw11-adapter/raw11-route.json").read_text())
assert isinstance(ids,list) and ids and all(type(i) is int and 0<=i<len(route["extra"]) for i in ids)
assert len(set(ids))==len(ids)
allowed={"propext","Classical.choice","Quot.sound"}
names=[]
proofs=[]
for i in ids:
    receipts=list((root/str(i)).rglob("selected-root-acceptance.json"))
    assert len(receipts)==1, (i,receipts)
    rp=receipts[0]
    r=json.loads(rp.read_text())
    manifest=rp.with_name("manifest.json")
    assert hashlib.sha256(manifest.read_bytes()).hexdigest()==r["manifest_sha256"]
    claim=r["claim"]
    table=route["extra"][i]
    ns=f"BB6.Agent5Raw11Extra{i}"
    assert r["status"]=="selected_root_accepted" and str(r["run_id"])==run and str(r["matrix_parent"])==str(i)
    assert r["artifact_name"]==f"raw11-extra-parent-{i}"
    assert claim["theorem"]==ns+".cover" and claim["parent_table"]==table and 0<=claim["weighted_bound"]<=4663
    assert set(r["axioms"])<=allowed
    assert json.loads(manifest.read_text())["claim"]==claim
    names.append(f"parent{i}")
    lines=[f"def parent{i} : PartialMachine := fun (q,b) => match q.val,b with"]
    for q,row in enumerate(table.split("_")):
        for bit,tri in enumerate((row[:3],row[3:])):
            if tri=="---": continue
            assert re.fullmatch(r"[01][LR][A-F]",tri)
            lines.append(f"  | {q},{str(bool(bit)).lower()} => some (some ⟨{str(tri[0]=='1').lower()},{str(tri[1]=='R').lower()},{ord(tri[2])-65}⟩)")
    lines+=["  | _,_ => none",f"theorem match{i} : parent{i} = {ns}.parent :=",
            "  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)",
            f"theorem cover{i} (B : Nat) (hB : 4663 ≤ B) : Cover (WeightedBound B) parent{i} := by",
            f"  rw [match{i}]",
            f"  exact Q0RosterConsume.liftCover (by omega) {ns}.cover",
            f"theorem member{i} : parent{i} ∈ prior := by",
            f"  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent{i}) = true := by decide +kernel",
            "  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h",
            "  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq",
            f"#print axioms match{i}",f"#print axioms member{i}",f"#print axioms cover{i}"]
    proofs.extend(lines)
source=[f"import {prior_module}","import Q0RosterConsume"]
source+=[f"import Agent5Raw11Extra{i}" for i in ids]
source+=["set_option maxRecDepth 100000","set_option maxHeartbeats 0",
         f"namespace {target_ns}","open BB6Coverage BB6.Agent13BlankDelay",
         "open BB6.Agent47PhaseFrontier (tableCode)",
         f"def prior : List PartialMachine := {prior_ns}.remaining"]
source+=proofs
source+=[f"def closed : List PartialMachine := [{', '.join(names)}]",
         "def remaining : List PartialMachine := Q0RosterConsume.removeCovered prior closed",
         f"theorem census : (prior.length, remaining.length) = ({prior_count},{prior_count-len(ids)}) := by decide +kernel",
         "theorem nodup : (closed.map tableCode).Nodup := by decide +kernel",
         "theorem cover_from_remaining (B : Nat) (hB : 4663 ≤ B)",
         "    (hRemaining : ∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) :",
         "    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=",
         f"  {prior_cover} B hB",
         "    (Q0RosterConsume.consume B prior closed (by",
         "      intro p hp",
         "      simp [closed] at hp"]
if len(ids)>1:
    source+=["      rcases hp with "+" | ".join(["rfl"]*len(ids))]
    source += [f"      · exact cover{i} B hB" for i in ids]
else:
    source += ["      subst p",f"      exact cover{ids[0]} B hB"]
source+=["    ) hRemaining)","#print axioms census","#print axioms nodup","#print axioms cover_from_remaining",
         f"end {target_ns}"]
pathlib.Path(sys.argv[4]).write_text("\n".join(source)+"\n")
print(f"Generated exact conditional {prior_count}→{prior_count-len(ids)} source for accepted roots {ids}")
