#!/usr/bin/env python3
"""Merge only same-run, exact-source shard manifests and hash-checked objects."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    src, dest = map(Path, sys.argv[1:])
    expected = {(e,g) for e in range(1,14,2) for g in range(4)}
    out = dest / "compiled"
    out.mkdir(parents=True, exist_ok=True)
    modules = {}
    merged = None
    for e,g in sorted(expected):
        root=src/f"h272-shard-e{e}-g{g}"
        manifest=json.loads((root/"manifest.json").read_text())
        name=f"H272CutShardE{e}G{g}"
        assert manifest["claim"]["theorem"]==name+".shard"
        assert manifest["proof_source_revision"]==os.environ["GITHUB_SHA"]
        assert manifest["lean_version"].startswith("Lean (version 4.36.0-rc2"), manifest["lean_version"]
        if merged is None:
            merged=manifest
        else:
            assert manifest["lean_version"]==merged["lean_version"]
            assert manifest["lean_binary"]["sha256"]==merged["lean_binary"]["sha256"]
        assert any(m["module"]==name for m in manifest["modules"])
        for entry in manifest["modules"]:
            mod=entry["module"]
            rel=Path(entry["olean_path"])
            assert not rel.is_absolute() and ".." not in rel.parts
            source=root/"compiled"/rel
            assert sha(source)==entry["olean_sha256"], source
            if mod in modules:
                assert modules[mod]["module_identity_sha256"]==entry["module_identity_sha256"], mod
            else:
                target=out/rel
                target.parent.mkdir(parents=True,exist_ok=True)
                shutil.copy2(source,target)
                modules[mod]=entry
    assert merged is not None
    assert {f"H272CutShardE{e}G{g}" for e,g in expected} <= modules.keys()
    merged["modules"]=list(modules.values())
    merged["module_count"]=len(modules)
    merged["claim"]={"theorem":None,"parent_table":None,"weighted_bound":None}
    (dest/"manifest.json").write_text(json.dumps(merged,indent=2)+"\n")
    print("Merged",len(modules),"exact dependency-closed modules from 28 shards")

if __name__=="__main__":
    main()
