#!/usr/bin/env bash
set -euo pipefail

out=/tmp/raw55-union172-merged
art=/tmp/raw55-union172-artifacts
mkdir -p "$art"

# Each run is a completed, standard-axiom source-accepted local Cover.
# Union170 is the accepted 170-child source closure.
# ZeroRDFull contributes six E1=0RD children.
# LAOLFLFUnion contributes the accepted 41-child LA/OLF/LF refinement.
# OLFExtraD contributes the additional E1=0LF/F0=1RE child.
ids=(46970335232 46972174581 46401727508 46755910548)
for id in "${ids[@]}"; do
  test "$(gh run view "$id" --repo "$GITHUB_REPOSITORY" --json status,conclusion --jq '.status+":"+(.conclusion // "")')" = completed:success
  gh run download "$id" --repo "$GITHUB_REPOSITORY" --name compiled-lean-source-closure --dir "$art/$id"
done

python tools/merge_lean_closure_manifests.py "$art" --output-dir "$out/compiled" --manifest "$out/manifest.json" --expected-manifests "${#ids[@]}"

python3 - <<'PY'
from pathlib import Path
import shutil

out = Path('/tmp/raw55-union172-merged/compiled')
for bundle in Path('/tmp/raw55-union172-artifacts').iterdir():
    src = bundle / 'compiled'
    for p in src.rglob('*.lean'):
        dst = out / p.relative_to(src)
        if dst.exists():
            assert dst.read_bytes() == p.read_bytes(), str(dst)
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(p, dst)
PY
