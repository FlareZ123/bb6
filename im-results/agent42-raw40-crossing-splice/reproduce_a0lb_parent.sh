#!/usr/bin/env bash
# Assemble the ten independently compiled A1=0LB child closures and check
# the complete parent Cover/exactness theorem in Lean 4.36.0-rc2.
set -euo pipefail

: "${LEAN_DEPS:?set LEAN_DEPS to the accepted Canonical77 dependency directory}"
: "${CHILD_ARTIFACTS:?set CHILD_ARTIFACTS to the directory containing downloaded child artifacts}"
: "${LOG_FILE:?set LOG_FILE to the parent audit log path}"
LEAN=${LEAN:-lean}
root="$(cd "$(dirname "$0")/../agent19-raw40-cut" && pwd)"
expected=(0LC 0LE 0RC 0RE 1LB 1LC 1LE 1RB 1RC 1RE)
mkdir -p "$root/a0lb"

found=0
for child in "${expected[@]}"; do
  artifact="$CHILD_ARTIFACTS/raw40-a0lb-child-$child"
  test -d "$artifact/root"
  test -s "$artifact/root/Raw40A0LBBase.olean"
  test -s "$artifact/shards/manifest.json"
  cp "$artifact/root"/*.olean "$root/"
  mkdir -p "$root/a0lb/$child/shards"
  cp "$artifact/shards"/*.olean "$root/a0lb/$child/shards/"
  cp "$artifact/shards/manifest.json" "$root/a0lb/$child/shards/"
  test -s "$root/a0lb/$child/shards/Raw40C0LB${child}All.olean"
  found=$((found + 1))
done
test "$found" -eq 10

shard_paths=()
for child in "${expected[@]}"; do
  shard_paths+=("$root/a0lb/$child/shards")
done
export LEAN_PATH="$root:$LEAN_DEPS:$(IFS=:; echo "${shard_paths[*]}")"
cd "$root"
"$LEAN" --version
"$LEAN" -j1 -o Raw40A0LB.olean Raw40A0LB.lean | tee "$LOG_FILE"

python3 - "$LOG_FILE" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
assert not re.search(r'\b(sorryAx|native_decide)\b', s), 'forbidden axiom/decision procedure in source audit'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name in ('children', 'all_quotient', 'exact_weighted'):
    m = re.search(r"'BB6\\.Agent19Raw40\\.A0LB\\." + name + r"' depends on axioms: \\[([^\\]]*)\\]", s)
    assert m, f'missing axiom report for {name}'
    axioms = set(m.group(1).split(', '))
    assert axioms <= allowed, (name, axioms)
print('PASS: Raw40 A1=0LB children, all_quotient, and exact_weighted use only standard Lean axioms.')
PY
