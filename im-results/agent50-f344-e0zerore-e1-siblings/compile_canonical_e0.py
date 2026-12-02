#!/usr/bin/env python3
"""Thin original-source consumer of the accepted E0=0RE closure."""
from pathlib import Path
import hashlib,json,subprocess,sys
ROOT=Path(__file__).resolve().parents[2]
A=ROOT/"im-results/agent4-raw109/audit_axioms.py"
inputs,out=map(lambda p:Path(p).resolve(),sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
manifest,=inputs.rglob("manifest.json")
src=manifest.parent/"compiled"
data=json.loads(manifest.read_text())
assert "E0ZeroREComplete" in {r["module"] for r in data["roots"]}
subprocess.run([sys.executable,str(A),str(manifest.parent/"audit.log"),"BB6.Agent50E0ZREComplete.complete"],check=True,cwd=ROOT)
args=[sys.executable,str(ROOT/"tools/lean_compile_closure.py"),"--workdir",str(out/"compiled"),"--jobs","1","--source-root",str(src),"--precompiled-manifest",str(manifest),"--precompiled-dir",str(src),"--manifest",str(out/"manifest.json"),"--label","Raw0 canonical E0 refinement","--theorem","BB6.Agent50Raw0CanonicalE0.open_sound","--parent-table","1RB---_0LA---_------_------_------_------","--weighted-bound","14413","--artifact-name","raw0-canonical-e0-closure"]
for e in data["modules"]:
    mod=e["module"];p=src/Path(*mod.split(".")).with_suffix(".lean")
    with p.open("rb") as f:assert hashlib.file_digest(f,"sha256").hexdigest()==e["source_sha256"]
    args+=["--override",f"{mod}={p}"]
args+=[str(ROOT/"im-results/agent34-f344-f1rd/Raw0F344Canonical.lean"),str(ROOT/"im-results/agent50-f344-e0zerore-e1-siblings/Raw0CanonicalE0.lean")]
subprocess.run(args,check=True,cwd=ROOT)
