#!/usr/bin/env bash
# Compile the Raw44 top-level conditional join from five authenticated proof
# closures: B10LA, B10RB, B10RD, B11RC, and B1LC.
set -euo pipefail
D=im-results/agent16-raw44
M=/tmp/raw44-top-b10la-precompiled
O=/tmp/raw44-top-b10la-proof
mkdir -p "$M" "$O"

# Materialize compressed repository Lean sources before resolving artifact shadows.
python im-results/agent13-coverage/unpack.py

python - "$M" \
  /tmp/raw44-b1rc-parent-proof \
  /tmp/raw44-b10la-parent-proof \
  /tmp/raw44-b1lc-proof \
  /tmp/raw44-b1rb-proof \
  /tmp/raw44-b1rd-proof \
  /tmp/raw44-b1rc-proof <<'PY'
import hashlib
import json
import shutil
import sys
from pathlib import Path

out, *inputs = map(Path, sys.argv[1:])
entries = {}
merged = None
revisions = set()
conflicts = []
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
            if entries[module]["module_identity_sha256"] != entry["module_identity_sha256"]:
                conflicts.append({
                    "module": module,
                    "chosen_identity": entries[module]["module_identity_sha256"],
                    "alternate_identity": entry["module_identity_sha256"],
                    "chosen_source_sha256": entries[module]["source_sha256"],
                    "alternate_source_sha256": entry["source_sha256"],
                    "source_equal": entries[module]["source_sha256"] == entry["source_sha256"],
                })
            # Keep the first candidate (the B10LA parent closure is supplied
            # first). The closure compiler below reuses an object only when its
            # source hash and complete dependency identities match; all other
            # candidates are recompiled from their retained source copy.
            continue
        rel = Path(entry["olean_path"])
        assert not rel.is_absolute() and ".." not in rel.parts
        assert rel == Path(module.replace(".", "/") + ".olean")
        for suffix, key in [(".lean", "source_sha256"), (".olean", "olean_sha256")]:
            src = directory / rel.with_suffix(suffix)
            assert hashlib.sha256(src.read_bytes()).hexdigest() == entry[key], (module, suffix)
            dst = out / rel.with_suffix(suffix)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
        entries[module] = entry
merged["modules"] = [entries[name] for name in sorted(entries)]
merged["module_count"] = len(entries)
merged["source_revisions"] = sorted(revisions)
(out / "manifest.json").write_text(json.dumps(merged, indent=2) + "\n")
(out / "merge-conflicts.json").write_text(json.dumps(conflicts, indent=2) + "\n")
print("Merged", len(entries), "authenticated module objects from", len(inputs), "proof closures")
print("Recorded", len(conflicts), "cross-run identity conflicts for dependency-closure revalidation")

# The artifact sources are retained only for generated modules absent from the
# checkout. Prefer current checkout sources for every matching module basename.
present = set()
for source in Path(".").rglob("*.lean"):
    if any(part in {".git", ".lake", "build", "dist"} for part in source.parts):
        continue
    present.add(source.stem)
removed = []
for source in out.rglob("*.lean"):
    if source.stem in present:
        removed.append(source.name)
        source.unlink()
print("Removed", len(removed), "shadow source copies; retained unique generated sources")
PY

printf '#!/bin/sh\nexec lean -j1 "$@"\n' > /tmp/raw44-top-lean
chmod +x /tmp/raw44-top-lean
python tools/lean_compile_closure.py --workdir "$O" --jobs 3 --lean /tmp/raw44-top-lean \
  --source-root "$M" --precompiled-manifest "$M/manifest.json" --precompiled-dir "$M" \
  --manifest "$O/manifest.json" --label raw44-top-b10la-join \
  --theorem BB6.Agent16Raw44TopJoinB10LA.complete \
  --artifact-name raw44-top-b10la-join-proof \
  --provenance-input "$D/Raw44TopJoinB10LA.lean" \
  --provenance-input "$D/Raw44B10LAClosed.lean" \
  --provenance-input "$D/Raw44B1RCClosed.lean" \
  --provenance-input "$D/Raw44B1RCComplete.lean" \
  "$D/Raw44TopJoinB10LA.lean" 2>&1 | tee "$O/audit.log"
python im-results/agent4-raw109/audit_axioms.py "$O/audit.log" \
  BB6.Agent16Raw44TopJoinB10LA.complete
