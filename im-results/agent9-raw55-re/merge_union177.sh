#!/usr/bin/env bash
set -euo pipefail

out=/tmp/raw55-union177-merged
art=/tmp/raw55-union177-artifacts
mkdir -p "$art"

# Combine accepted 74-residual union and nine independently verified 1RA parents.
ids=(47756387613 47757330773 47759853903 47759658248 47760663273)
for id in "${ids[@]}"; do
  test "$(gh run view "$id" --repo "$GITHUB_REPOSITORY" --json status,conclusion --jq '.status+":"+(.conclusion // "")')" = completed:success
  gh run download "$id" --repo "$GITHUB_REPOSITORY" --name compiled-lean-source-closure --dir "$art/$id"
done

python tools/merge_lean_closure_manifests.py "$art" --output-dir "$out/compiled" --manifest "$out/manifest.json" --expected-manifests "${#ids[@]}" --hardlink

python3 - <<'PY'
from pathlib import Path
import os

out = Path('/tmp/raw55-union177-merged/compiled')
for bundle in Path('/tmp/raw55-union177-artifacts').iterdir():
    src = bundle / 'compiled'
    for p in src.rglob('*.lean'):
        dst = out / p.relative_to(src)
        if dst.exists():
            assert dst.read_bytes() == p.read_bytes(), str(dst)
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            os.link(p, dst)
PY
