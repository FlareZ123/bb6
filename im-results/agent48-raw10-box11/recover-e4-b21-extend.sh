#!/usr/bin/env bash
# Consume the original accepted B8 extension and B21 branch, without replay.
set -euo pipefail
e4_counter_fetch 15673372368 157e472b6217cb57b5b3a96c8eb178d85b0207063ac989ec86572a1591d4af25
e4_counter_fetch 15633087972 48d3435b9c854099e8c82119868a842867bc7ff081c11336c22b1a9f75ed5398
mkdir -p "$E4_COUNTER_ROOT"/{accepted8,b21}
unzip -q "$E4_COUNTER_ROOT/15673372368.zip" -d "$E4_COUNTER_ROOT/accepted8"
for f in E4B21.tar.gz E4B21-sweep-deps.tar.gz E4B21-generic-deps.tar.gz; do
  unzip -p "$E4_COUNTER_ROOT/15633087972.zip" "$f" | tar xz -C "$E4_COUNTER_ROOT/b21"
done
for log in "$E4_COUNTER_ROOT/accepted8/Box11E4B8Extend.log" "$E4_COUNTER_ROOT/b21/E4B21Cover.log"; do
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log"
done
export LEAN_PATH="$E4_COUNTER_ROOT/accepted8:$E4_COUNTER_ROOT/b21:$LEAN_PATH"
if [[ "${E4_FINAL:-0}" == 1 ]]; then
  source "$D/recover-e4-final.sh"
  return
fi
cp "$D/Box11E4B21Extend.lean" "$WORK/"
lean -j1 -o Box11E4B21Extend.olean Box11E4B21Extend.lean | tee Box11E4B21Extend.log
grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4B21Extend.log
grep -F "source_weighted_of_two' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4B21Extend.log
if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' Box11E4B21Extend.log; then exit 1; fi
mkdir -p /tmp/box11-e4-output
cp Box11E4B21Extend.{lean,olean,log} /tmp/box11-e4-output/
printf '%s\n' '15673372368 accepted B8 extension' '15633087972 accepted B21 branch' > /tmp/box11-e4-output/DEPENDENCIES.txt
