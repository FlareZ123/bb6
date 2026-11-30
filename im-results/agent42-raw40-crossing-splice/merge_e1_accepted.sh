#!/usr/bin/env bash
# Consume the exact independently accepted Raw40 E1 closures without replay.
set -euo pipefail
base=/tmp/raw40-e1-accepted
mkdir -p "$base/bundles" "$base/merged"
while read -r module run artifact digest; do
  dest="$base/bundles/$run"
  mkdir -p "$dest"
  test "$(gh run view "$run" --repo "$GITHUB_REPOSITORY" --json status,conclusion --jq '.status+":"+(.conclusion // "")')" = completed:success
  meta=$(gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$artifact")
  jq -e --argjson run "$run" --argjson id "$artifact" --arg digest "sha256:$digest" \
    '.id == $id and .workflow_run.id == $run and .name == "compiled-lean-source-closure" and .expired == false and .digest == $digest' <<< "$meta" >/dev/null
  curl -fsSL --retry 3 -H "Authorization: Bearer $GH_TOKEN" -H 'Accept: application/vnd.github+json' \
    "https://api.github.com/repos/$GITHUB_REPOSITORY/actions/artifacts/$artifact/zip" -o "$base/archive.zip"
  echo "$digest  $base/archive.zip" | sha256sum -c -
  unzip -q "$base/archive.zip" -d "$dest"
  rm "$base/archive.zip"
  test -s "$dest/manifest.json"
  test -s "$dest/compiled/$module.olean"
  test -s "$dest/compiled/$module.lean"
  jq -e --arg module "$module" 'any(.roots[]; .module == $module)' "$dest/manifest.json" >/dev/null
  echo "Accepted input: $module run=$run artifact=$artifact digest=$digest"
done <<'PINS'
Raw40E1Eighteen 46266314349 15317987419 7dae2be292eb94ae11ddab1f6670ca6ebefc486805fcaedaa85a6a0092e3c2f2
Raw40E1Shard01 46299211256 15326190990 fa99ebad8e5233b41b8f5bbff061c88caa4cc347dc977a60c9bc838367622ab4
Raw40E1Shard02 46299215966 15325478625 4b88aa56c4011f6b5eebfa7803129003d67f97cb1595ec17bceb242bebcbc140
Raw40E1Shard03 46320369661 15334680212 2b4746674f08c4c1cbebd05c1e613dcd5a587bc640d5ab9643b7e833b5cc9a9e
Raw40E1Shard05 46320376770 15333709992 7c480be855ef8492ac35b53e28c40b75cbdbc2c5af43539d84561e4f5bc17c84
Raw40E1Shard06 46320380832 15333889344 55e7d3afdbdeb9290a38289f50a5358dd2da7115e0a235e27b212ff4b03935e9
Raw40E1Shard12 46320402804 15334532545 f0df4a2a3c13251e135cf03561e4f527ad5090eb3c46604df08dbebbadad49dd
Raw40E1Shard13 46320406886 15334084909 18c3aadaac6860c218a5f8aab36151d4a920feca19bdb3e7f4560cc66e4cb425
PINS
python tools/merge_lean_closure_manifests.py "$base/bundles" \
  --output-dir "$base/merged/compiled" --manifest "$base/merged/manifest.json" --expected-manifests 8
python - "$base" <<'PY'
from pathlib import Path
import hashlib
import json
import shutil
import sys

base = Path(sys.argv[1])
out = base / "merged" / "compiled"
for bundle in sorted((base / "bundles").iterdir()):
    src = bundle / "compiled"
    for path in src.rglob("*.lean"):
        dst = out / path.relative_to(src)
        if dst.exists():
            assert dst.read_bytes() == path.read_bytes(), f"conflicting source {dst}"
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dst)
manifest = json.loads((base / "merged" / "manifest.json").read_text())
for entry in manifest["modules"]:
    path = out / Path(entry["olean_path"]).with_suffix(".lean")
    assert hashlib.sha256(path.read_bytes()).hexdigest() == entry["source_sha256"], path
print("PASS: exact compiled source copies", manifest["module_count"])
PY
