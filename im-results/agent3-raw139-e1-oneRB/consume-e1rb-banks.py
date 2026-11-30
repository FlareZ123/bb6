#!/usr/bin/env python3
"""Compose any exact set of accepted E1=1RB C1 child banks without replaying their checkers.\nUsage: consume-e1rb-banks.py OUTPUT PINS.json\n"""
import hashlib, json, os, pathlib, re, shutil, subprocess, sys, zipfile
P=pathlib.Path
ROOT=P.cwd()
subprocess.run([sys.executable,"im-results/agent13-coverage/unpack.py"],check=True)
SRC=ROOT/"im-results/agent3-raw139-e1-oneRB"
OUT=P(sys.argv[1]).resolve()
OUT.mkdir(parents=True,exist_ok=True)
banks=OUT/"banks"; banks.mkdir(exist_ok=True)
objects=OUT/"objects"; objects.mkdir(exist_ok=True)
sources=OUT/"sources"; sources.mkdir(exist_ok=True)
RESIDUAL=[0,2,4,5,6,8,9,10,13,15,17,18,19,20,21,22,23]
PINS=json.loads(P(sys.argv[2]).read_text())
codes=sorted(p[0] for p in PINS)
assert codes and len(codes)==len(set(codes)) and set(codes)<=set(RESIDUAL)
remaining=[i for i in RESIDUAL if i not in codes]
ns="BB6.Agent3Raw139E1OneRBFull"
root=OUT/"Raw139E1OneRBFull.lean"
lines=["import Raw139E1OneRBC1Split"]+[f"import A3E1OneRBC1Code{i:02d}Cover" for i in codes]
lines += ["set_option maxRecDepth 1000000","set_option maxHeartbeats 0",f"namespace {ns}",
 "open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay",
 "open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent3PackedAudit BB6.Agent3PackedCycle",
 "open BB6.Agent3Raw139E1OneRBC1Split",
 "def bound : Nat := 1048576",
 f"def remaining : List (Fin 24) := {remaining}",
 f"theorem remaining_count : remaining.length = {len(remaining)} := by decide",
 "theorem remaining_nodup : remaining.Nodup := by decide"]
for i in codes:
    childns=f"BB6.Agent3Raw139E1OneRBC1Code{i:02d}"
    lines += [f"theorem accepted{i} : Cover (WeightedBound bound) (child {i}) := by",
      f"  have he : child {i} = {childns}.parent := tableOK_sound _ _ (by decide +kernel)",
      "  rw [he]",f"  refine lift_cover ?_ {childns}.weighted","  decide +kernel"]
disj=" ∨ ".join([f"i = {i}" for i in codes]+["i ∈ remaining"])
disjj=disj.replace("i =","j =").replace("i ∈","j ∈")
lines += ["theorem cover_of_remaining (h : ∀ i ∈ remaining, Cover (WeightedBound bound) (child i)) :",
 "    Cover (WeightedBound bound) BB6.Agent3Raw139E1OneRBC1Split.parent := by",
 "  apply cover_of_residual bound (by decide)","  intro i hi",
 f"  have ht : ∀ j : Fin 24, j ∈ residual → {disjj} := by decide +kernel",
 f"  have hc : {disj} := ht i hi",
 "  rcases hc with "+"|".join(["hc"]*(len(codes)+1))]
lines += [f"  · subst i; exact accepted{i}" for i in codes]+["  · exact h i hc"]
thm="cover_of_remaining"
if not remaining:
    lines += ["theorem weighted : Cover (WeightedBound bound) BB6.Agent3Raw139E1OneRBC1Split.parent := by",
      "  apply cover_of_remaining","  intro i hi","  simp [remaining] at hi"]
    thm="weighted"
lines += [f"#print axioms {thm}",f"end {ns}"]
root.write_text("\n".join(lines)+"\n")
(OUT/"pins.json").write_text(json.dumps(PINS))
(OUT/"remaining.json").write_text(json.dumps(remaining))

def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
lean=P(subprocess.check_output(["lean","--print-prefix"],text=True).strip())/"bin/lean"
assert sha(lean)=="db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
records={}; receipts=[]; revisions=set(); roots={}; provenance={}; base=None
for code,aid,digest,expected_bound in PINS:
    z=banks/f"{aid}.zip"
    dest=banks/str(aid);dest.mkdir(exist_ok=True)
    with z.open("wb") as f:
        subprocess.run(["gh","api",f"repos/FlareZ123/bb6/actions/artifacts/{aid}/zip"],stdout=f,check=True)
    assert sha(z)==digest,(aid,"zip hash")
    with zipfile.ZipFile(z) as f:f.extractall(dest)
    z.unlink()
    theorem=f"BB6.Agent3Raw139E1OneRBC1Code{code:02d}.weighted"
    ms=[p for p in dest.rglob("manifest.json") if json.loads(p.read_text()).get("claim",{}).get("theorem")==theorem]
    assert len(ms)==1,(aid,ms)
    manifest=ms[0]; m=json.loads(manifest.read_text()); claim=m["claim"]
    assert m["lean_binary"]["sha256"]==sha(lean)
    table=claim["parent_table"];table=json.loads(table) if isinstance(table,str) else table
    assert table==[7,24,11,24,14,code,24,16,24,7,24,24],(aid,table)
    b=claim["weighted_bound"]
    assert isinstance(b,int) and 12<=b<=1048576 and (expected_bound is None or b==expected_bound),(aid,b)
    logs=list(dest.rglob("log"))
    assert logs,(aid,"no audit")
    s="\n".join(p.read_text() for p in logs)
    ma=re.search(r"'"+re.escape(theorem)+r"' depends on axioms: \[([^\]]*)\]",s)
    assert (ma and {x.strip() for x in ma.group(1).split(",") if x.strip()}<={"propext","Classical.choice","Quot.sound"}) or ("'"+theorem+"' does not depend on any axioms" in s),(aid,"audit")
    if base is None:base=m
    revisions.update(x for x in m.get("source_revisions",[]) if x)
    if m.get("proof_source_revision"):revisions.add(m["proof_source_revision"])
    for root in m.get("roots",[]):roots[(root.get("module",""),root.get("source_sha256",""))]=root
    for item in m.get("provenance_inputs",[]):provenance.setdefault(item.get("path",""),set()).add(item.get("sha256",""))
    srcs={};objs={}
    for p in dest.rglob("*.lean"):srcs.setdefault(p.stem,[]).append(p)
    for p in dest.rglob("*.olean"):objs.setdefault(p.name,[]).append(p)
    for row in m["modules"]:
        mod=row["module"]; rel=P(row["olean_path"])
        assert not rel.is_absolute() and ".." not in rel.parts
        obj=next((p for p in objs.get(rel.name,[]) if sha(p)==row["olean_sha256"]),None)
        assert obj is not None,(aid,mod,"object")
        src=next((p for p in srcs.get(mod.split(".")[-1],[])+[ROOT/row["source_path"]] if p.is_file() and sha(p)==row["source_sha256"]),None)
        assert src is not None,(aid,mod,"source")
        if mod in records:
            assert records[mod]["source_sha256"]==row["source_sha256"],(aid,mod,"source identity")
            if records[mod]["module_identity_sha256"]!=row["module_identity_sha256"]:
                print("Shared source, different object identity; closure compiler must recompile incompatible descendants:",mod,flush=True)
            continue
        records[mod]=row
        t=sources/(mod.replace(".","/")+".lean");t.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,t)
        t=objects/rel;t.parent.mkdir(parents=True,exist_ok=True);os.link(obj,t)
    receipts.append({"artifact_id":aid,"zip_sha256":digest,"manifest_sha256":sha(manifest),"claim":claim})
    print("Authenticated",code,aid,b,len(m["modules"]),flush=True)
    shutil.rmtree(dest)
merged=dict(base)
merged.update(label="Raw139 E1=1RB exact child banks",artifact_name="raw139-e1-oneRB-banks",source_revisions=sorted(revisions),modules=[records[k] for k in sorted(records)],module_count=len(records),roots=[roots[k] for k in sorted(roots)],claim={"theorem":None,"parent_table":None,"weighted_bound":None},proof_source_revision=None,precompiled_core=None)
merged["provenance_inputs"]=[{"path":p,"sha256":next(iter(ds))} for p,ds in sorted(provenance.items()) if len(ds)==1]
merged["provenance_variants"]=[{"path":p,"variants":[{"sha256":d} for d in sorted(ds)]} for p,ds in sorted(provenance.items()) if len(ds)>1]
merged["workflow"]={"name":"merged exact child banks","run_id":None,"run_attempt":None,"workflow_head_sha":None}
manifest=OUT/"merged-manifest.json";manifest.write_text(json.dumps(merged,indent=2))
(OUT/"producer-receipts.json").write_text(json.dumps(receipts,indent=2))
cmd=[sys.executable,"tools/lean_compile_closure.py","--source-root",str(SRC),"--workdir",str(OUT/"compiled"),"--jobs","2","--precompiled-manifest",str(manifest),"--precompiled-dir",str(objects),"--manifest",str(OUT/"manifest.json"),"--label","Raw139 E1=1RB composition","--theorem",ns+"."+thm,"--parent-table","[7,24,11,24,14,24,24,16,24,7,24,24]","--weighted-bound","1048576","--artifact-name","raw139-E1RB-composed","--provenance-input",str(P(__file__).resolve()),"--provenance-input",str(P(sys.argv[2]).resolve()),str(root)]
for mod in sorted(records):cmd+=["--override",f"{mod}={sources/(mod.replace('.','/')+'.lean')}"]
subprocess.run(cmd,check=True)
