#!/usr/bin/env bash
set -euo pipefail
art=/tmp/raw55-union170-inputs
out=/tmp/lean-source-closure/compiled
manifest=/tmp/raw55-union170-manifest.json
mkdir -p "$art" "$out"
# Both input roots have passed their complete original-source gates.
while read -r id aid revision root status; do
  test "$(gh run view "$id" --repo "$GITHUB_REPOSITORY" --json status,conclusion,headSha --jq '.status+":"+(.conclusion // "")+":"+ .headSha')" = "completed:$status:$revision"
  test "$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$id/artifacts" --jq ".artifacts[] | select(.id == $aid and .name == \"compiled-lean-source-closure\" and .expired == false) | .id")" = "$aid"
  gh run download "$id" --repo "$GITHUB_REPOSITORY" --name compiled-lean-source-closure --dir "$art/$id"
  python - "$art/$id/manifest.json" "$revision" "$root" <<'PY'
import json,sys
m=json.load(open(sys.argv[1]))
assert m["proof_source_revision"]==sys.argv[2], (sys.argv[1],m.get("proof_source_revision"))
assert any(r["module"]==sys.argv[3] for r in m["roots"]), (sys.argv[1],m["roots"])
PY
done <<'PINS'
46965674055 15652192807 564e1ff8d8733f5f067f0d5634995ee10cc7f96b Raw55Union169 success
46966804338 15653454585 2ab6197187c3cd0a1abd810aa83d04d3a3f18d6a Raw55Z1LFFinal success
PINS
# Hard links are safe here: all downloaded inputs are immutable; the
# compiler reuses matching objects in the same workdir, or rebuilds them
# only after the input directories have been removed.
python tools/merge_lean_closure_manifests.py "$art" --output-dir "$out" --manifest "$manifest" --expected-manifests 2 --hardlink
python - <<'PY'
from pathlib import Path
import os
out=Path('/tmp/lean-source-closure/compiled')
for bundle in Path('/tmp/raw55-union170-inputs').iterdir():
    src=bundle/'compiled'
    for p in src.rglob('*.lean'):
        dst=out/p.relative_to(src)
        if dst.exists():
            assert dst.read_bytes()==p.read_bytes(), str(dst)
        else:
            dst.parent.mkdir(parents=True,exist_ok=True)
            os.link(p,dst)
PY
rm -rf "$art"
