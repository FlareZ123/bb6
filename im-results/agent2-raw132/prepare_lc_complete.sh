#!/usr/bin/env bash
# Assemble the final LC Cover from individually accepted original-source audits.
# Usage: prepare_lc_complete.sh PARENT_RUN 1LA=RUN 1LB=RUN 1LD=RUN ... 1RF=RUN
# Prerequisites: Lean 4.36.0-rc2, gh authenticated for Actions read, the pinned
# Raw13 and Raw30 dependency artifacts at /tmp/raw132-deps and /tmp/raw132-raw30.
set -euo pipefail
repo="${GITHUB_REPOSITORY:-FlareZ123/bb6}"
root="$(cd "${GITHUB_WORKSPACE:-$PWD}" && pwd)/im-results/agent2-raw132"
work="${RUNNER_TEMP:-/tmp}/raw132-lc-complete"
mkdir -p "$work"
parent="$1"; shift
[[ "$parent" =~ ^[0-9]+$ ]]
declare -A runs
for arg in "$@"; do
  [[ "$arg" =~ ^(1LA|1LB|1LD|0LE|1LE|1RE|0LF|0RF|1LF|1RF)=([0-9]+)$ ]]
  branch="${BASH_REMATCH[1]}"
  [[ -z "${runs[$branch]+x}" ]]
  runs[$branch]="${BASH_REMATCH[2]}"
done
[[ ${#runs[@]} = 10 ]]
check_run() {
  local id="$1" module="$2"
  gh run view "$id" --repo "$repo" --json conclusion,displayTitle,headSha |
    python3 -c 'import json,sys; x=json.load(sys.stdin); assert x["conclusion"]=="success" and x["displayTitle"]=="Lean closure: im-results/agent2-raw132/"+sys.argv[1]+".lean",x; print(x["headSha"])' "$module"
}
check_run "$parent" Raw132LCParent > "$work/parent-source-sha"
gh run download "$parent" --repo "$repo" -n compiled-lean-source-closure -D "$work/parent"
parentdir="$(dirname "$(find "$work/parent" -name Raw132LCParent.olean -print -quit)")"
test -f "$parentdir/Raw132LCParent.olean"
depsdir="$(dirname "$(find /tmp/raw132-deps -name BB6Coverage.olean -print -quit)")"
packdir="$(dirname "$(find /tmp/raw132-raw30 -name PackedCut.olean -print -quit)")"
test -f "$depsdir/BB6Coverage.olean"
test -f "$packdir/PackedCut.olean"
paths=("$parentdir" "$depsdir" "$packdir")
: > "$work/accepted-children.tsv"
for b in 1LA 1LB 1LD 0LE 1LE 1RE 0LF 0RF 1LF 1RF; do
  module="Raw132E01LCD1$b"
  id="${runs[$b]}"
  source="$(check_run "$id" "$module")"
  dest="$work/$b"; mkdir -p "$dest"
  gh run download "$id" --repo "$repo" -n standalone-lean-source-closure -D "$dest"
  child="$(dirname "$(find "$dest" -name "$module.olean" -print -quit)")"
  test -f "$child/$module.olean"
  test -f "$child/proof/${module}Root.olean"
  # A successful source run must have produced this exact exported theorem.
  grep -F "'BB6.Agent20$module.exact_cover' depends on axioms:" "$child/root.log"
  ! grep -q sorryAx "$child/root.log"
  # Preserve only compiled imports and final audit after extraction.
  find "$dest" -type f ! -name "*.olean*" ! -name "root.log" -delete
  paths+=("$child" "$child/proof")
  if [[ -d "$child/hardproof" ]]; then paths+=("$child/hardproof"); fi
  printf '%s\t%s\t%s\n' "$b" "$id" "$source" >> "$work/accepted-children.tsv"
done
export LEAN_PATH="$(IFS=:; echo "${paths[*]}")"
lean -o "$work/Raw132LCComplete.olean" "$root/Raw132LCComplete.lean" 2>&1 | tee "$work/root.log"
python3 - "$work/root.log" <<'PY'
import re,sys
log=open(sys.argv[1]).read()
for theorem in ['all_children','cover']:
    m=re.search(r"'BB6.Agent46Raw132LCComplete\."+theorem+r"' depends on axioms: \[([^\]]*)\]", log)
    assert m,log
    assert set(x.strip() for x in m[1].split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}
print('PASS exact E0=1LC parent Cover')
PY
