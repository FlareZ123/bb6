#!/usr/bin/env bash
set -euo pipefail

out=/tmp/raw55-union175-merged
art=/tmp/raw55-union175-artifacts
mkdir -p "$art"

# Combine the accepted 80-residual union with the exact OLF1LB parent.
ids=(47524652397 47587411688)
for id in "${ids[@]}"; do
  test "$(gh run view "$id" --repo "$GITHUB_REPOSITORY" --json status,conclusion --jq '.status+":"+(.conclusion // "")')" = completed:success
  gh run download "$id" --repo "$GITHUB_REPOSITORY" --name compiled-lean-source-closure --dir "$art/$id"
done

python tools/merge_lean_closure_manifests.py "$art" --output-dir "$out/compiled" --manifest "$out/manifest.json" --expected-manifests "${#ids[@]}"

python3 - <<'PY'
from pathlib import Path
import shutil

out = Path('/tmp/raw55-union175-merged/compiled')
for bundle in Path('/tmp/raw55-union175-artifacts').iterdir():
    src = bundle / 'compiled'
    for p in src.rglob('*.lean'):
        dst = out / p.relative_to(src)
        if dst.exists():
            assert dst.read_bytes() == p.read_bytes(), str(dst)
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(p, dst)
PY
