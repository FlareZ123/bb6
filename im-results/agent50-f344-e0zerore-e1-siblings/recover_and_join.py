#!/usr/bin/env python3
"""Recover the twelve exact E0=0RE source-compiled closures.

The original 46326823561 jobs all reached Lean source SUCCESS and printed
the root axiom audit, then failed solely while creating the manifest because
a nonexistent provenance-input path was supplied. The immutable ZIPs are
checked against the original SHA256s, and only the recorded source/olean
closures are used. No discovery, regeneration, or broad recompilation.
"""
from pathlib import Path
import hashlib, json, os, subprocess, sys
ROOT = Path(__file__).resolve().parents[2]
D = Path(__file__).resolve().parent
RUN = 46326823561
REV = "913db5df932f54bceaf7eec4d102a81f7bd12f75"
A = ROOT / "im-results/agent4-raw109/audit_axioms.py"
C = ROOT / "tools/lean_compile_closure.py"
entries = json.loads((D / "artifacts.json").read_text())
inputs, out = map(lambda p: Path(p).resolve(), sys.argv[1:3])
out.mkdir(parents=True, exist_ok=True)
def run(*a):
    subprocess.run(a, cwd=ROOT, check=True)
def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()
staged = out / "sources"
staged.mkdir(exist_ok=True)
source_map = {}
for e in entries:
    path = inputs / e["move"]
    audit = path / "audit.log"
    compiled = path / "compiled"
    t = e["theorem"]
    run(sys.executable,str(A),str(audit),t)
    log = audit.read_text()
    assert f"SUCCESS: compiled {e['modules']} project modules" in log
    assert "ERROR: provenance input does not exist:" in log and "agent50-f344-e0zerore-e1-siblings/emit.py" in log
    cfg = path / "data" / (e["move"] + ".json")
    config = json.loads(cfg.read_text())
    assert config["parent"] == "1RB0RC0LA---1LD---1LE---0RE" + e["move"] + "------"
    assert config["bound"] == 7014
    for file, digest in config["sha256"].items():
        assert sha(path/"data"/file) == digest, (e["move"],file)
    overrides = []
    for src in sorted(compiled.rglob("*.lean")):
        rel = src.relative_to(compiled)
        module = ".".join(rel.with_suffix("").parts)
        assert (compiled/rel.with_suffix(".olean")).is_file()
        overrides += ["--override",f"{module}={src}"]
        dest = staged/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        if dest.exists():
            assert sha(dest) == sha(src), f"conflicting source copy: {module}"
        else:
            dest.write_bytes(src.read_bytes())
        source_map[module] = dest
    manifest = path/"manifest.json"
    run(sys.executable,str(C),*overrides,"--source-root",str(compiled),
        "--manifest-only","--artifact-dir",str(compiled),
        "--allow-missing-objects","--require-source-copy",
        "--manifest",str(manifest),"--label","recovered exact E0ZRE "+e["move"],
        "--theorem",t,"--weighted-bound","7014",
        "--parent-table","1RB0RC_0LA---_1LD---_1LE---_0RE"+e["move"]+"_------",
        "--provenance-input",str(audit),"--provenance-input",str(cfg),
        "--provenance-input",str(D/"artifacts.json"),
        str(compiled/(e["module"]+".lean")))
    data = json.loads(manifest.read_text())
    assert len(data["modules"]) == e["modules"]
    assert e["module"] in {m["module"] for m in data["modules"]}
    data["recovered_from"] = {"run_id": RUN, "artifact_id":e["id"], "zip_sha256":e["sha"],
        "source_revision":REV, "recovery_revision":data["proof_source_revision"]}
    data["proof_source_revision"] = REV
    data["source_revisions"] = [REV]
    manifest.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    print("RECOVERED",e["move"],e["modules"],t,flush=True)
merged = out/"compiled"
manifest = out/"merged-manifest.json"
run(sys.executable,str(ROOT/"tools/merge_lean_closure_manifests.py"),str(inputs),
    "--expected-manifests",str(len(entries)),"--output-dir",str(merged),"--manifest",str(manifest))
args = [sys.executable,str(C),"--workdir",str(merged),"--jobs","1",
    "--source-root",str(staged),"--precompiled-manifest",str(manifest),
    "--precompiled-dir",str(merged),"--manifest",str(out/"manifest.json"),
    "--label","E0=0RE complete parent","--theorem","BB6.Agent50E0ZREComplete.complete",
    "--parent-table","1RB0RC_0LA---_1LD---_1LE---_0RE---_------",
    "--weighted-bound","7014","--artifact-name","f344-e0zerore-complete-closure"]
for module,src in sorted(source_map.items()):
    args += ["--override",f"{module}={src}"]
args += ["--provenance-input",str(D/"artifacts.json"),
    "--provenance-input",str(Path(__file__).resolve()),"--provenance-input",str(manifest),
    str(ROOT/"im-results/agent34-f344-f1rd/E0ZeroREJoin.lean"),
    str(D/"E0ZeroREComplete.lean")]
run(*args)
result = json.loads((out/"manifest.json").read_text())
new = {m["module"] for m in result["modules"]} - set(result["precompiled_core"]["reused_modules"])
assert new == {"E0ZeroREJoin","E0ZeroREComplete"}, new
print("PASS: recovered all 12 source closures and compiled only the two new parent consumers",flush=True)
