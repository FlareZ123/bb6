#!/usr/bin/env bash
set -euo pipefail
art=/tmp/raw55-union169-inputs
out=/tmp/lean-source-closure/compiled
manifest=/tmp/raw55-union169-manifest.json
mkdir -p "$art" "$out"
# The last two roots compiled and printed standard-axiom refinements, but
# their reporting-count gates failed. The new root must re-audit the
# transitive union; they are not treated as successful workflow runs.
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
46848891232 15588356336 c8f487594807a66b051bfc39ecfb8da9b62fefd7 Raw55Recovered54 success
46848739869 15588655849 76e37199fc910c88238c86e5f18728a12f57ded3 Raw55WholeSibling93 success
46848439269 15587567738 9b77002618623f236f3d0dcd9b8a3982fe4474c1 Raw55RecoveredLB1A success
46849819241 15591227115 f989133e8a48c3d9da47dd4d0448495aad1cd90a Raw55ZeroRCFull success
46846442039 15588686496 b9d859b9f7f5b2291c55a5c1bfb079ecf9fd3301 Raw55LB1BatchB failure
46847943107 15588997362 5ddeb20b4a3e672573e364337546d684d4715036 Raw55OLFBatchNew failure
PINS
# Hard links are safe here: all downloaded inputs are immutable; the
# compiler reuses matching objects in the same workdir, or rebuilds them
# only after the input directories have been removed.
python tools/merge_lean_closure_manifests.py "$art" --output-dir "$out" --manifest "$manifest" --expected-manifests 6 --hardlink
python - <<'PY'
from pathlib import Path
import os
out=Path('/tmp/lean-source-closure/compiled')
for bundle in Path('/tmp/raw55-union169-inputs').iterdir():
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
