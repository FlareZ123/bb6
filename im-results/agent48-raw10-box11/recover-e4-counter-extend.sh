#!/usr/bin/env bash
# Source this after the accepted E4 extension dependencies are recovered.
# Recover the independently checked B2 and B4 closures; do not recompile them.
set -euo pipefail
E4_COUNTER_ROOT="$WORK/counter-extend"
mkdir -p "$E4_COUNTER_ROOT"
e4_counter_fetch() {
  local id="$1" digest="$2" zip="$E4_COUNTER_ROOT/$1.zip"
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$zip"
  printf '%s  %s\n' "$digest" "$zip" | sha256sum -c -
}
e4_counter_fetch 15420084032 a6d4c0daa82d62d91ba5512b5c1f43a7631ed7f750e36a9bba135f6212eb8c20
e4_counter_fetch 15425390845 528ae61aed0fb52e9000d572ea2722bcf37d2070797c58f1015bf9e0dad2ae30
e4_counter_fetch 15423956659 4f04649bd3693badc752e6d5ec4c4792f9bff0775935ec846cc9778f0d10bfd5
e4_counter_fetch 15422803353 60e96c234c2d1c46738c031ea1f52faf1c675702e19a3649a410832ac6e011c9
e4_counter_fetch 15423267175 a0b558efe610c908a349bf608360c0aa28808bf0845be4c11ceb39cd76839a78
e4_counter_fetch 15524698599 f707b6dc157bf913db611b886fdee6c3c16b7eff4bad74e20b5c0d86407d730b
e4_counter_fetch 15524804633 db4138e4656154dcccbc6e1d922cce1c0f45ed93f41770c6e8c29e94a9744f57
for dir in ext b2 b4 far0 far1 counter full; do mkdir -p "$E4_COUNTER_ROOT/$dir"; done
unzip -q "$E4_COUNTER_ROOT/15420084032.zip" -d "$E4_COUNTER_ROOT/ext"
unzip -p "$E4_COUNTER_ROOT/15425390845.zip" E4B2.tar.gz | tar xz -C "$E4_COUNTER_ROOT/b2"
unzip -p "$E4_COUNTER_ROOT/15425390845.zip" E4B2-conditional-deps.tar.gz | tar xz -C "$E4_COUNTER_ROOT/b2"
unzip -p "$E4_COUNTER_ROOT/15423956659.zip" E4B4.tar.gz | tar xz -C "$E4_COUNTER_ROOT/b4"
unzip -p "$E4_COUNTER_ROOT/15423956659.zip" E4B4-sweep-deps.tar.gz | tar xz -C "$E4_COUNTER_ROOT/b4"
unzip -p "$E4_COUNTER_ROOT/15422803353.zip" ExtraFAR.tar.gz | tar xz -C "$E4_COUNTER_ROOT/far0"
unzip -p "$E4_COUNTER_ROOT/15423267175.zip" ExtraFAR.tar.gz | tar xz -C "$E4_COUNTER_ROOT/far1"
unzip -q "$E4_COUNTER_ROOT/15524698599.zip" -d "$E4_COUNTER_ROOT/counter"
unzip -q "$E4_COUNTER_ROOT/15524804633.zip" -d "$E4_COUNTER_ROOT/full"
grep -F "source_branch_sound_next' depends on axioms: [propext, Classical.choice, Quot.sound]" "$E4_COUNTER_ROOT/ext/Box11E4Extend.log"
grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$E4_COUNTER_ROOT/full/E4B2Full.log"
grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$E4_COUNTER_ROOT/b4/E4B4Cover.log"
export LEAN_PATH="$E4_COUNTER_ROOT/ext:$E4_COUNTER_ROOT/full:$E4_COUNTER_ROOT/b2:$E4_COUNTER_ROOT/b4:$E4_COUNTER_ROOT/far0:$E4_COUNTER_ROOT/far1:$E4_COUNTER_ROOT/counter:$LEAN_PATH"
if [[ "${E4_B24_EXTEND:-0}" == 1 ]]; then
  e4_counter_fetch 15580789989 4a59e1f3de7078955281a8b7f840041ad56e076ddd0be4f6ec08837c9559e966
  mkdir -p "$E4_COUNTER_ROOT/accepted"
  unzip -q "$E4_COUNTER_ROOT/15580789989.zip" -d "$E4_COUNTER_ROOT/accepted"
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$E4_COUNTER_ROOT/accepted/Box11E4CounterExtend.log"
  export LEAN_PATH="$E4_COUNTER_ROOT/accepted:$LEAN_PATH"
  source "$D/recover-e4-b24-extend.sh"
  return 0
fi
cp "$D/Box11E4CounterExtend.lean" "$WORK/"
lean -j1 -o Box11E4CounterExtend.olean Box11E4CounterExtend.lean | tee Box11E4CounterExtend.log
grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4CounterExtend.log
if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' Box11E4CounterExtend.log; then exit 1; fi
mkdir -p /tmp/box11-e4-output
cp Box11E4CounterExtend.{lean,olean,log} /tmp/box11-e4-output/
printf '%s\n' '15420084032 E4 extension' '15425390845 B2 conditional' '15423956659 B4 complete and sweep dependencies' '15422803353 FAR I1' '15423267175 FAR I7' '15524698599 counter proofs' '15524804633 B2 complete' > /tmp/box11-e4-output/DEPENDENCIES.txt
