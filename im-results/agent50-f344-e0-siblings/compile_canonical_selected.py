#!/usr/bin/env python3
"""Consume successful exact E0 parent certificates in the accepted 31-cut.

No residual is removed by a count assertion alone: the generated Lean checker
must accept the original TNF cut with the actual imported parent tables and
proofs, and the final soundness theorem must pass the axiom audit.
"""
from pathlib import Path
import hashlib, json, re, subprocess, sys
ROOT = Path(__file__).resolve().parents[2]
A = ROOT / "im-results/agent4-raw109/audit_axioms.py"
POSITIONS = {"0LF":5, "0RA":6, "0RB":7, "0RC":8, "0RD":9, "0RF":11,
             "1LA":12, "1LF":17, "1RA":18, "1RB":19, "1RC":20,
             "1RD":21, "1RE":22}
P0 = "1RB---_0LA---_------_------_------_------"
BASE = "BB6.Agent50Raw0CanonicalBoth"
OUT = "BB6.Agent50Raw0CanonicalSelected"
def run(*a):
    subprocess.run(a, cwd=ROOT, check=True)
def sha(p):
    with p.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def load(path):
    man, = path.rglob("manifest.json")
    return man, json.loads(man.read_text())
def audit(man, theorem):
    run(sys.executable, str(A), str(man.parent/"audit.log"), theorem)
def main():
    inputs, out = map(lambda p:Path(p).resolve(),sys.argv[1:3])
    out.mkdir(parents=True,exist_ok=True)
    base, b = load(inputs/"base")
    assert b["claim"] == {"theorem":BASE+".sound","parent_table":P0,"weighted_bound":14413}
    assert "Raw0CanonicalBoth" in {r["module"] for r in b["roots"]}
    for th in ("checked","count","sound"): audit(base, BASE+"."+th)
    parents = {}
    manifests = [(base,b)]
    for p in sorted(inputs.iterdir()):
        if p.name == "base": continue
        move = p.name
        assert move in POSITIONS, move
        name = ("Zero" if move[0]=="0" else "One")+move[1:]
        module = "Raw0E0"+name
        th = "BB6.Agent50Raw0E0."+name+"."+module+".closed"
        man, d = load(p)
        claim = d["claim"]
        assert claim["theorem"] == th, (move,claim)
        assert claim["parent_table"] == "1RB0RC_0LA---_1LD---_1LE---_"+move+"---_------", claim
        bound = claim["weighted_bound"]
        assert type(bound) is int and bound >= 0
        assert module in {r["module"] for r in d["roots"]}, move
        audit(man,th)
        parents[move] = (module,th.rsplit(".",1)[0],bound)
        manifests.append((man,d))
    assert parents, "no newly closed parent supplied"
    # Verify sources and record exact aliases; do not silently substitute names.
    paths = {}
    for man,d in manifests:
        for e in d["modules"]:
            mod=e["module"]
            p=man.parent/"compiled"/Path(*mod.split(".")).with_suffix(".lean")
            assert p.is_file() and sha(p)==e["source_sha256"],mod
            if mod in paths: assert sha(paths[mod])==e["source_sha256"],mod
            else: paths[mod]=p
    # Inherit the accepted E0/remaining F1 cut literally. Only replace the
    # exact E0 unresolved child positions; kernel check validates table identity.
    orig = paths["Raw0CanonicalE0"].read_text()
    layers = orig[orig.index("def layer3 "):orig.index("def openF1Cut ")]
    start=layers.index("byCutMove [")+len("byCutMove [")
    end=layers.index("])",start)
    terms=[s.strip() for s in layers[start:end].split(",")]
    assert len(terms)==24, terms
    for move,(module,ns,bound) in parents.items():
        i=POSITIONS[move]
        assert terms[i]==".unresolved",(move,i,terms[i])
        terms[i]=f".bounded {ns}.table {bound} {ns}.closed"
    layers=layers[:start]+"\n    "+",\n    ".join(terms)+"\n  "+layers[end:]
    bound=max([14413]+[p[2] for p in parents.values()])
    count=31-len(parents)
    source = out/"Raw0CanonicalSelected.lean"
    source.write_text("import Raw0CanonicalBoth\n"+"".join("import "+p[0]+"\n" for p in parents.values())+f"""
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {OUT}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot BB6.Agent1Raw133
open BB6.Agent34F344Canonical (p0 p4 root support nohalt)
def B : Nat := {bound}
{layers}
def cut : Cut := layer0 (.bounded p4 14413 BB6.Agent50F344F1.Complete.f1_complete)
theorem checked : check B p0 2 cut = true := by decide +kernel
theorem count : (residuals p0 2 cut).length = {count} := by rfl
theorem sound : ∀ m, compatible p0 m →
    WeightedBound B m ∨
      ∃ e ∈ residuals p0 2 cut, TNFQuotientCompatible e.2 m := by
  intro m hm
  exact BB6.Agent46CanonicalCut.sound B p0 2 cut (by decide) support root nohalt checked m
    (compatible_quotient_of_compatible _ _ hm)
#print axioms checked
#print axioms count
#print axioms sound
end {OUT}
""")
    # Exact duplicate compiled identities must agree. Hardlink the input objects
    # into the merged cache, avoiding an extra multi-GB physical copy.
    merged=out/"merged"
    manifest=out/"merged-manifest.json"
    run(sys.executable,str(ROOT/"tools/merge_lean_closure_manifests.py"),
        str(inputs),"--expected-manifests",str(len(manifests)),
        "--output-dir",str(merged),"--manifest",str(manifest),"--hardlink")
    args=[sys.executable,str(ROOT/"tools/lean_compile_closure.py"),
        "--workdir",str(out/"compiled"),"--jobs","1","--precompiled-manifest",str(manifest),
        "--precompiled-dir",str(merged),"--manifest",str(out/"manifest.json"),
        "--label",f"Raw0 exact canonical {count}-residual cut",
        "--theorem",OUT+".sound","--parent-table",P0,
        "--weighted-bound",str(bound),"--artifact-name","raw0-canonical-selected-closure"]
    for mod,p in sorted(paths.items()): args += ["--override",f"{mod}={p}"]
    for man,_ in manifests: args += ["--provenance-input",str(man)]
    args += ["--provenance-input",str(Path(__file__).resolve()),str(source)]
    run(*args)
    result=json.loads((out/"manifest.json").read_text())
    actual_new={e["module"] for e in result["modules"]}-set(result["precompiled_core"]["reused_modules"])
    assert actual_new=={"Raw0CanonicalSelected"},actual_new
    print("RAW0_SELECTED",sorted(parents),"bound",bound,"remaining",count,flush=True)
if __name__=="__main__": main()
