#!/usr/bin/env bash
set -euo pipefail
out=/tmp/raw55-laolf-merged
art=/tmp/raw55-laolf-artifacts
mkdir -p "$art"
ids=(46313541702 46314708657 46314712530 46314717429 46317356643 46318722424 46320083275 46321945666)
if [[ "${1:-}" == lf ]]; then
  ids+=(46303370410 46305274478 46305279165 46305284411)
fi
for id in "${ids[@]}"; do
  test "$(gh run view "$id" --repo "$GITHUB_REPOSITORY" --json status,conclusion --jq '.status+":"+(.conclusion // "")')" = completed:success
  gh run download "$id" --repo "$GITHUB_REPOSITORY" --name compiled-lean-source-closure --dir "$art/$id"
done
python tools/merge_lean_closure_manifests.py "$art" --output-dir "$out/compiled" --manifest "$out/manifest.json" --expected-manifests "${#ids[@]}"
python3 - <<'PY'
from pathlib import Path
import shutil
out = Path('/tmp/raw55-laolf-merged/compiled')
for bundle in Path('/tmp/raw55-laolf-artifacts').iterdir():
    src = bundle / 'compiled'
    for p in src.rglob('*.lean'):
        dst = out / p.relative_to(src)
        if dst.exists():
            assert dst.read_bytes() == p.read_bytes(), str(dst)
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(p, dst)
PY
