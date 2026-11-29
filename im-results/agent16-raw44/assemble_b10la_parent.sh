#!/usr/bin/env bash
# Inputs: exact generated 10-child source bundle and both accepted RE closures.
set -euo pipefail
D=im-results/agent16-raw44
S=/tmp/raw44-b10la-source
P=/tmp/raw44-b10la-precompiled
O=/tmp/raw44-b10la-parent
mkdir -p "$P" "$O" "$S/1RC" "$S/1LE"
# Merge the two independently accepted RE import closures. The closure tool
# independently verifies the source hash, compiler, object hash, and all
# transitive import identities before reusing each object.
python - "$P" /tmp/raw44-0re /tmp/raw44-1re <<'PY'
import hashlib
import json
import shutil
import sys
from pathlib import Path

out, *inputs = map(Path, sys.argv[1:])
entries = {}
merged = None
revisions = set()
for directory in inputs:
    manifest = json.loads((directory / "manifest.json").read_text())
    assert manifest["schema_version"] == 1
    if merged is None:
        merged = manifest.copy()
    else:
        assert manifest["lean_version"] == merged["lean_version"]
        assert manifest["lean_binary"]["sha256"] == merged["lean_binary"]["sha256"]
    revisions.update(manifest.get("source_revisions", [manifest["proof_source_revision"]]))
    for entry in manifest["modules"]:
        module = entry["module"]
        if module in entries:
            assert entries[module]["module_identity_sha256"] == entry["module_identity_sha256"], module
            continue
        rel = Path(entry["olean_path"])
        assert not rel.is_absolute() and ".." not in rel.parts
        assert rel == Path(module.replace(".", "/") + ".olean")
        for suffix, key in [(".lean", "source_sha256"), (".olean", "olean_sha256")]:
            src = directory / rel.with_suffix(suffix)
            assert hashlib.sha256(src.read_bytes()).hexdigest() == entry[key], module
            dst = out / rel.with_suffix(suffix)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
        entries[module] = entry
merged["modules"] = [entries[n] for n in sorted(entries)]
merged["module_count"] = len(entries)
merged["source_revisions"] = sorted(revisions)
(out / "manifest.json").write_text(json.dumps(merged, indent=2) + "\n")
print("Merged", len(entries), "accepted module objects")
PY
# The source bundle already includes the earlier ten children. Reconstruct
# the two later accepted children with the retained witness inventories.
python "$D/reproduce_b1lc.py" "$S/1RC" --b1 0LA --c1 1RC --module-nodes 650 \
  --ngram-group-size 4 --ngram-max-bytes 70000 --witnesses "$D/0LA-1RC-witnesses.json.gz"
python "$D/reproduce_b1lc.py" "$S/1LE" --b1 0LA --c1 1LE --module-nodes 650 \
  --ngram-group-size 4 --ngram-max-bytes 70000 --witnesses "$D/0LA-1LE-candidate-witnesses.json"
# Use the current tracked support modules rather than duplicate generated
# copies. Split any large literal cut at theorem boundaries.
rm -rf "$S/support"
python "$D/reshard_closed.py" --max-bytes 70000 "$S"/*/*Part*.lean
python im-results/agent13-coverage/unpack.py
# Prefer sources unpacked from the current checkout or generated in S.
# Artifact manifests also carry source copies for generated modules; remove only
# those copies whose basename already resolves from ROOT or S. Keep unique
# generated sources in P so their authenticated precompiled objects can be reused.
python - "$P" "$S" <<'PY'
from pathlib import Path
import sys

precompiled, generated = map(Path, sys.argv[1:])
roots = [Path("."), generated]
present = set()
for root in roots:
    for source in root.rglob("*.lean"):
        if any(part in {".git", ".lake", "build", "dist"} for part in source.parts):
            continue
        present.add(source.stem)
removed = []
for source in precompiled.rglob("*.lean"):
    if source.stem in present:
        removed.append(source.name)
        source.unlink()
print(f"Removed {len(removed)} shadow source copies from precompiled root")
PY
printf '#!/bin/sh\nexec lean -j1 "$@"\n' > /tmp/raw44-parent-lean
chmod +x /tmp/raw44-parent-lean
ROOT="$D/Raw44B10LAClosed.lean"
THM=BB6.Agent16Raw44B10LAClosed.complete_cover
python tools/lean_compile_closure.py --workdir "$O" --jobs 3 --lean /tmp/raw44-parent-lean \
  --source-root "$S" --precompiled-manifest "$P/manifest.json" --precompiled-dir "$P" \
  --manifest "$O/manifest.json" --label raw44-b10la-complete --theorem "$THM" \
  --parent-table '1RB---_1RC0LA_0RD---_1LD1LB_------_------' --weighted-bound 7107 \
  --artifact-name raw44-b10la-parent-proof "$ROOT" 2>&1 | tee "$O/audit.log"
python im-results/agent4-raw109/audit_axioms.py "$O/audit.log" "$THM"
