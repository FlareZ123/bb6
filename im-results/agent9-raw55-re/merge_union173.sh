#!/usr/bin/env bash
set -euo pipefail

out=/tmp/raw55-union173-merged
art=/tmp/raw55-union173-artifacts
mkdir -p "$art"

# Each run is a completed source-accepted local refinement.
# Union172 preserves the six ZeroRD removals from the 101-row baseline.
# BatchA and BatchB contain the frozen complete E1=1RE subparent banks.
ids=(47001332803 47224150027 47224159714)
for id in "${ids[@]}"; do
  test "$(gh run view "$id" --repo "$GITHUB_REPOSITORY" --json status,conclusion --jq '.status+":"+(.conclusion // "")')" = completed:success
  gh run download "$id" --repo "$GITHUB_REPOSITORY" --name compiled-lean-source-closure --dir "$art/$id"
done

python tools/merge_lean_closure_manifests.py "$art" --output-dir "$out/compiled" --manifest "$out/manifest.json" --expected-manifests "${#ids[@]}"

python3 - <<'PY'
from pathlib import Path
import shutil

out = Path('/tmp/raw55-union173-merged/compiled')
for bundle in Path('/tmp/raw55-union173-artifacts').iterdir():
    src = bundle / 'compiled'
    for p in src.rglob('*.lean'):
        dst = out / p.relative_to(src)
        if dst.exists():
            assert dst.read_bytes() == p.read_bytes(), str(dst)
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(p, dst)
PY
