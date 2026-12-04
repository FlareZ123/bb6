#!/usr/bin/env bash
set -euo pipefail
out=/tmp/olf874-merged
art=/tmp/olf874-artifacts
mkdir -p "$art"
# Pinned original-source acceptance runs for the two independent certificates.
ids=(47416935867 47418039304)
for id in "${ids[@]}"; do
  test "$(gh run view "$id" --repo "$GITHUB_REPOSITORY" --json status,conclusion --jq '.status+":"+(.conclusion // "")')" = completed:success
  gh run download "$id" --repo "$GITHUB_REPOSITORY" --name compiled-lean-source-closure --dir "$art/$id"
done
python tools/merge_lean_closure_manifests.py "$art" --output-dir "$out/compiled" --manifest "$out/manifest.json" --expected-manifests "${#ids[@]}"
python3 - <<'PY'
from pathlib import Path
import shutil
out = Path('/tmp/olf874-merged/compiled')
for bundle in Path('/tmp/olf874-artifacts').iterdir():
    for p in (bundle/'compiled').rglob('*.lean'):
        dst=out/p.relative_to(bundle/'compiled')
        if dst.exists():
            assert dst.read_bytes()==p.read_bytes(), str(dst)
        else:
            dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(p,dst)
PY
