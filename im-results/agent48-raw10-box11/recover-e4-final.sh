#!/usr/bin/env bash
# Continue only from the accepted B21 parent and accepted branch artifacts.
set -euo pipefail
e4_counter_fetch 15673354364 c954c9d361b2b330b8a871081d299526bd723de3518e45706c3883124919b1da
mkdir -p "$E4_COUNTER_ROOT/accepted21"
unzip -q "$E4_COUNTER_ROOT/15673354364.zip" -d "$E4_COUNTER_ROOT/accepted21"
grep -F "source_weighted_of_two' depends on axioms: [propext, Classical.choice, Quot.sound]" "$E4_COUNTER_ROOT/accepted21/Box11E4B21Extend.log"
export LEAN_PATH="$E4_COUNTER_ROOT/accepted21:$LEAN_PATH"
fetch_final_branch() {
  local b="$1" id="$2" digest="$3"
  local dir="$E4_COUNTER_ROOT/final$b" zip="$E4_COUNTER_ROOT/$id.zip"
  [[ "$id" =~ ^[0-9]+$ && "$digest" =~ ^[a-f0-9]{64}$ ]]
  e4_counter_fetch "$id" "$digest"
  mkdir -p "$dir"
  for f in "E4B$b.tar.gz" "E4B$b-generic-deps.tar.gz"; do
    unzip -p "$zip" "$f" | tar xz -C "$dir"
  done
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$dir/E4B${b}Cover.log"
  export LEAN_PATH="$dir:$LEAN_PATH"
}
fetch_final_branch 18 "${B18_ID:?}" "${B18_SHA:?}"
cp "$D/Box11E4B18Extend.lean" "$WORK/"
lean -j1 -o Box11E4B18Extend.olean Box11E4B18Extend.lean | tee Box11E4B18Extend.log
grep -F "source_weighted_of_one' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4B18Extend.log
mkdir -p /tmp/box11-e4-output
cp Box11E4B18Extend.{lean,olean,log} /tmp/box11-e4-output/
if [[ "${E4_FULL:-0}" == 1 ]]; then
  fetch_final_branch 22 "${B22_ID:?}" "${B22_SHA:?}"
  cp "$D/Box11E4Full.lean" "$WORK/"
  lean -j1 -o Box11E4Full.olean Box11E4Full.lean | tee Box11E4Full.log
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4Full.log
  cp Box11E4Full.{lean,olean,log} /tmp/box11-e4-output/
fi
if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' /tmp/box11-e4-output/*.log; then exit 1; fi
printf '%s\n' "15673354364 accepted B21 parent" "$B18_ID accepted B18 branch" "${B22_ID:-} B22 branch (if supplied)" > /tmp/box11-e4-output/DEPENDENCIES.txt
