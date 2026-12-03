#!/usr/bin/env bash
# Called from the exact accepted B2/B4 closure recovery, no tree replay.
set -euo pipefail
e4_counter_fetch 15582643742 dd5057136941ffa414a21b03e3ee89dc75122ef1427a3e7591cb68fe93192fa5
e4_counter_fetch 15421679498 58d1ddad5d94a5f5a3f48d7a3a5c400575c308d40fbe7083209a997a15860b85
e4_counter_fetch 15422413061 d7685d30495bd073ae492c0a0a64c79a93ad9a2983e4d61287b24c86cdf1e992
mkdir -p "$E4_COUNTER_ROOT"/{b24,far2,far3}
for f in E4B24.tar.gz E4B24-conditional-deps.tar.gz E4B24-sweep-deps.tar.gz; do
  unzip -p "$E4_COUNTER_ROOT/15582643742.zip" "$f" | tar xz -C "$E4_COUNTER_ROOT/b24"
done
unzip -p "$E4_COUNTER_ROOT/15421679498.zip" ExtraFAR.tar.gz | tar xz -C "$E4_COUNTER_ROOT/far2"
unzip -p "$E4_COUNTER_ROOT/15422413061.zip" ExtraFAR.tar.gz | tar xz -C "$E4_COUNTER_ROOT/far3"
grep -F "source_weighted_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]" "$E4_COUNTER_ROOT/b24/E4B24Cover.log"
export LEAN_PATH="$E4_COUNTER_ROOT/b24:$E4_COUNTER_ROOT/far2:$E4_COUNTER_ROOT/far3:$LEAN_PATH"
if [[ "${E4_B8_EXTEND:-0}" == 1 ]]; then
  source "$D/recover-e4-b8-extend.sh"
  return 0
fi
for m in E4B24Full Box11E4B24Extend; do
  cp "$D/$m.lean" "$WORK/"
  lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$m.log"
  if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$m.log"; then exit 1; fi
done
mkdir -p /tmp/box11-e4-output
cp E4B24Full.{lean,olean,log} Box11E4B24Extend.{lean,olean,log} /tmp/box11-e4-output/
printf '%s\n' '15580789989 accepted B2/B4 extension' '15582643742 B24 conditional' '15421679498 FAR matrix 2' '15422413061 FAR matrix 3' '15422803353 FAR matrix 0' '15423267175 FAR matrix 1' > /tmp/box11-e4-output/DEPENDENCIES.txt
