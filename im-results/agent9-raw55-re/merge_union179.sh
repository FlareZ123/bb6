#!/usr/bin/env bash
set -euo pipefail

out=/tmp/raw55-union179-merged
art=/tmp/raw55-union179-artifacts
mkdir -p "$art"

# Join the accepted Union178 and the eight disjoint D/G/I batch covers.
ids=(47807662915 47759664229 47760932004 47764021846)
for id in "${ids[@]}"; do
  test "$(gh run view "$id" --repo "$GITHUB_REPOSITORY" --json status,conclusion --jq '.status+":"+(.conclusion // "")')" = completed:success
  name=compiled-lean-source-closure
  gh run download "$id" --repo "$GITHUB_REPOSITORY" --name "$name" --dir "$art/$id"
done

python tools/merge_lean_closure_manifests.py "$art" --output-dir "$out/compiled" --manifest "$out/manifest.json" --expected-manifests "${#ids[@]}" --hardlink

python3 - <<'PY'
from pathlib import Path
import os

out = Path('/tmp/raw55-union179-merged/compiled')
for bundle in Path('/tmp/raw55-union179-artifacts').iterdir():
    src = bundle / 'compiled'
    if not src.is_dir(): src = bundle
    for p in src.rglob('*.lean'):
        dst = out / p.relative_to(src)
        if dst.exists():
            assert dst.read_bytes() == p.read_bytes(), str(dst)
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            os.link(p, dst)
PY
