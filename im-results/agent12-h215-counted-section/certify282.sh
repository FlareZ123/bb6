#!/usr/bin/env bash
set -euo pipefail
# All evaluator imports must have been compiled on LEAN_PATH.
d="${1:-/tmp/h215}"
here="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$d"
lean -o "$d/H215WalkJoin.olean" "$here/H215WalkJoin.lean"
lean --run "$here/H215Generate282.lean" "$d"
cd "$d"
lean -o H215Checkpoints.olean H215Checkpoints.lean
seq 0 32 | xargs -P "${H215_JOBS:-4}" -I '{}' bash -ec 'i="$1"; lean -j1 -o "H215Block$i.olean" "H215Block$i.lean" > "H215Block$i.log" 2>&1 || { cat "H215Block$i.log"; exit 1; }; cat "H215Block$i.log"' _ '{}'
lean -o H215Certified282.olean H215Certified282.lean | tee certified282.log
! grep -E 'sorryAx|declaration uses .sorry.' H215Block*.log certified282.log
