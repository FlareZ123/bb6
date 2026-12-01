#!/usr/bin/env bash
# Consume the four independently checked residual witnesses at the exact
# receiving conditional branch. No partition or counter replay.
set -euo pipefail
D="$1"
Z=/tmp/box11-zips
fetch() {
  local id="$1" digest="$2" zip="$Z/$1.zip"
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$zip"
  printf '%s  %s\n' "$digest" "$zip" | sha256sum -c -
}
fetch 15425390845 528ae61aed0fb52e9000d572ea2722bcf37d2070797c58f1015bf9e0dad2ae30
fetch 15423956659 4f04649bd3693badc752e6d5ec4c4792f9bff0775935ec846cc9778f0d10bfd5
fetch 15422803353 60e96c234c2d1c46738c031ea1f52faf1c675702e19a3649a410832ac6e011c9
fetch 15423267175 a0b558efe610c908a349bf608360c0aa28808bf0845be4c11ceb39cd76839a78
fetch 15524698599 f707b6dc157bf913db611b886fdee6c3c16b7eff4bad74e20b5c0d86407d730b
mkdir -p join-b2 join-sweep join-far0 join-far1 join-counter
unzip -p "$Z/15425390845.zip" E4B2.tar.gz | tar xz -C join-b2
unzip -p "$Z/15425390845.zip" E4B2-conditional-deps.tar.gz | tar xz -C join-b2
unzip -p "$Z/15423956659.zip" E4B4-sweep-deps.tar.gz | tar xz -C join-sweep
unzip -p "$Z/15422803353.zip" ExtraFAR.tar.gz | tar xz -C join-far0
unzip -p "$Z/15423267175.zip" ExtraFAR.tar.gz | tar xz -C join-far1
unzip -q "$Z/15524698599.zip" -d join-counter
grep -F "source_weighted_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]" join-b2/E4B2Cover.log
grep -F "weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" join-counter/E4B2CounterRoot.log
grep -F "weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" join-counter/E4B2Index8Cover.log
export LEAN_PATH="$PWD/join-b2:$PWD/join-sweep:$PWD/join-far0:$PWD/join-far1:$PWD/join-counter:$LEAN_PATH"
cp "$D/E4B2Full.lean" .
lean -j1 -o E4B2Full.olean E4B2Full.lean | tee E4B2Full.log
grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" E4B2Full.log
if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' E4B2Full.log; then exit 1; fi
mkdir -p /tmp/box11-e2-output
cp E4B2Full.{lean,olean,log} /tmp/box11-e2-output/
# Preserve the dependency receipt; the original checked artifacts are the
# reusable closure, not this small adapter alone.
printf '%s\n' '15425390845 B2 conditional' '15423956659 sweep dependencies' '15422803353 FAR I1' '15423267175 FAR I7' '15524698599 counter proofs' > /tmp/box11-e2-output/DEPENDENCIES.txt
