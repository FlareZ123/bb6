#!/usr/bin/env bash
# Called with all predecessor dependency objects available. Reuse accepted B24 and B8 modules.
set -euo pipefail
e4_counter_fetch 15631625285 029ec982b3ce0e07aa0ef17f8ec01de32d882647fb6c2459b80aef4b8be2acf5
e4_counter_fetch 15632442114 3f6a5e92282aeff8f22aeabf36e0d78f97e34e5ed246df061c6a7f0aefb12c11
mkdir -p "$E4_COUNTER_ROOT"/{accepted24,b8}
unzip -q "$E4_COUNTER_ROOT/15631625285.zip" -d "$E4_COUNTER_ROOT/accepted24"
unzip -p "$E4_COUNTER_ROOT/15632442114.zip" E4B8.tar.gz | tar xz -C "$E4_COUNTER_ROOT/b8"
for log in "$E4_COUNTER_ROOT/accepted24/Box11E4B24Extend.log" "$E4_COUNTER_ROOT/b8/E4B8Cover.log"; do
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log"
done
export LEAN_PATH="$E4_COUNTER_ROOT/accepted24:$E4_COUNTER_ROOT/b8:$LEAN_PATH"
if [[ "${E4_B21_EXTEND:-0}" == 1 ]]; then
  source "$D/recover-e4-b21-extend.sh"
  return 0
fi
cp "$D/Box11E4B8Extend.lean" "$WORK/"
lean -j1 -o Box11E4B8Extend.olean Box11E4B8Extend.lean | tee Box11E4B8Extend.log
grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4B8Extend.log
if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' Box11E4B8Extend.log; then exit 1; fi
mkdir -p /tmp/box11-e4-output
cp Box11E4B8Extend.{lean,olean,log} /tmp/box11-e4-output/
printf '%s\n' '15631625285 accepted B24 extension' '15632442114 accepted B8 branch' > /tmp/box11-e4-output/DEPENDENCIES.txt
