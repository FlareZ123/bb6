#!/usr/bin/env bash
# Reconstruct preserved E2 recipes and check the whole source-connected branch.
set -euo pipefail
: "${B:?B1 code}"
: "${GH_TOKEN:?GitHub Actions token}"
ROOT="$(pwd)"
D="$ROOT/im-results/agent48-raw10-box11"
E="${E:-2}"
WORK=/tmp/box11-e2
mkdir -p "$WORK/deps" /tmp/box11-zips
for id in 15158192432 15250836225; do
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "/tmp/box11-zips/$id.zip"
done
printf '%s\n' \
 '783b0daa58f8d42e6bc49bb29b6cb743b70acc6070337faa2686aa02379c55e9  /tmp/box11-zips/15158192432.zip' \
 'bf8ed92ad5dc8a2ef10c0c86df6602c82afcf027d2cf149ff960239ef5b33706  /tmp/box11-zips/15250836225.zip' | sha256sum -c -
unzip -q /tmp/box11-zips/15158192432.zip -d "$WORK/deps"
unzip -p /tmp/box11-zips/15250836225.zip | tar xz -C "$WORK"
cp "$D"/{scan.py,Box11Core.lean,Box11BranchCore.lean,Box11Join.lean,e2-branch-tools.json.zlib.b64,e2-wide-tools.json.zlib.b64} "$WORK/"
cd "$WORK"
export LEAN_PATH="$WORK:$WORK/deps/tmp/a49-raw10-box6-probe:$WORK/deps/tmp/a49-box6-proof"
lean --version
python3 - <<'PY'
import base64,hashlib,json,pathlib,zlib
for f,h in [('e2-branch-tools.json.zlib.b64','669a55ee566958d485772d946a7fd39500570055ba133387799ff66edd6f6cf5'),('e2-wide-tools.json.zlib.b64','ec7eddd07ffb25b7ec707ec8d2e843f397c1083fbc1f7db7b1040057b3383e77')]:
    raw=zlib.decompress(base64.b64decode(pathlib.Path(f).read_text()))
    assert hashlib.sha256(raw).hexdigest()==h
    for name,source in json.loads(raw).items():pathlib.Path(name).write_text(source)
PY
for m in Box11Core Box11BranchCore Box11Join; do
  lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
done
if [[ "${TARGET:-}" == "e4b2partial" || "${TARGET:-}" == "e4b24partial" || "${TARGET:-}" == "e4b24split" || "${TARGET:-}" == "e2b4conditional" || "${TARGET:-}" == "e2b20conditional" || "${TARGET:-}" == "e2b24conditional" ]]; then
  cp "$D/Box11Conditional.lean" .
  lean -j1 -o Box11Conditional.olean Box11Conditional.lean | tee Box11Conditional.log
fi
if [[ "${TARGET:-}" == "e4b2join" ]]; then
  bash "$D/ci-e4-b2-join.sh" "$D"
  exit
fi
if [[ "${TARGET:-}" == "e4extrafar" ]]; then
  tar xzf "$ROOT/im-results/agent48-generic-block/source.tar.gz" -C "$WORK"
  sed -i '/^import FastThreeHoleAudit$/d' GenericSparseBlock.lean
  for m in GenericBlock GenericSparseBlock; do
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15177894575/zip" > /tmp/box11-zips/15177894575.zip
  python3 "$D/reproduce-extra-far.py" "$B" /tmp/box11-zips/15177894575.zip | tee ExtraFAR.log
  mkdir -p /tmp/box11-e2-output
  tar czf /tmp/box11-e2-output/ExtraFAR.tar.gz ExtraFAR*.lean ExtraFAR*.olean Generic{Block,SparseBlock}.{lean,olean} OneRASparse*.lean OneRASparse*.olean ExtraFAR.log
  exit
fi
if [[ "${TARGET:-}" == "e2cut" || "${TARGET:-}" == "e2extend" || "${TARGET:-}" == "e2b22extend" || "${TARGET:-}" == "e2triple" ]]; then
  bash "$D/ci-e2-cut.sh" "$D"
  exit
fi
if [[ "${TARGET:-}" == "e2waveparent" ]]; then
  # Reconstruct the previously accepted import graph, without rerunning the F0
  # BiDFA or the traveling wave. Consume the checked artifacts by exact digest.
  [[ "${WAVE_ARTIFACT:-}" =~ ^[0-9]+$ ]]
  [[ "${WAVE_DIGEST:-}" =~ ^[a-f0-9]{64}$ ]]
  TARGET=e2d22parent bash "$D/ci-e2-reduced.sh" "$D"
  for dir in "$PWD"/hosted-e2/B* "$PWD"/hosted-e2-reduced/B*; do
    export LEAN_PATH="$LEAN_PATH:$dir"
  done
  z="/tmp/box11-zips/15799316037.zip"
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15799316037/zip" > "$z"
  echo "91b9680048bff7e438f1ff8acfb65d421fb56b6492cd15d20d8c10f703d65fdb  $z" | sha256sum -c -
  unzip -jo "$z" "BiDFA.*" "E2B20F0BiDFA.*" "Box11E2ReducedF0.*" -d "$PWD"
  cmp "$D/Box11E2ReducedF0.lean" Box11E2ReducedF0.lean
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2ReducedF0.log
  z="/tmp/box11-zips/$WAVE_ARTIFACT.zip"
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$WAVE_ARTIFACT/zip" > "$z"
  echo "$WAVE_DIGEST  $z" | sha256sum -c -
  unzip -jo "$z" "F0*.olean" "F0*.lean" "F0*.log" -d "$PWD"
  cmp "$D/F0BlankRight.lean" F0BlankRight.lean
  mkdir -p wave-regenerated
  python3 "$D/f0-wave-generate.py" wave-regenerated
  for f in wave-regenerated/F0Wave*.lean; do cmp "$f" "$(basename "$f")"; done
  grep -E "never' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]" F0Wave.log
  cp "$D/Box11E2ReducedF0Wave.lean" .
  lean -j1 -o Box11E2ReducedF0Wave.olean Box11E2ReducedF0Wave.lean | tee Box11E2ReducedF0Wave.log
  if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' Box11E2ReducedF0Wave.log; then exit 1; fi
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2ReducedF0Wave.log
  cp Box11E2ReducedF0Wave.{lean,olean,log} /tmp/box11-e2-output/
  exit 0
fi
if [[ "${TARGET:-}" == "e2f0parent" ]]; then
  TARGET=e2d22parent bash "$D/ci-e2-reduced.sh" "$D"
  for dir in "$PWD"/hosted-e2/B* "$PWD"/hosted-e2-reduced/B*; do
    export LEAN_PATH="$LEAN_PATH:$dir"
  done
  cp "$ROOT/im-results/agent16-raw118/BiDFA.lean" .
  cp "$D/E2B20F0BiDFA.lean" "$D/Box11E2ReducedF0.lean" .
  for m in BiDFA E2B20F0BiDFA Box11E2ReducedF0; do
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
    if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$m.log"; then exit 1; fi
    cp "$m".{lean,olean,log} /tmp/box11-e2-output/
  done
  grep -F "BB6.Agent48E2B20F0.never' depends on axioms: [propext, Quot.sound]" E2B20F0BiDFA.log
  grep -F "BB6.Agent48Box11E2ReducedF0.source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2ReducedF0.log
  exit
fi
if [[ "${TARGET:-}" == "e2reduced" || "${TARGET:-}" == "e2parent" || "${TARGET:-}" == "e2pairparent" || "${TARGET:-}" == "e2eightparent" || "${TARGET:-}" == "e2cycleparent" || "${TARGET:-}" == "e2counterparent" || "${TARGET:-}" == "e2lateparent" || "${TARGET:-}" == "e2d22parent" ]]; then
  bash "$D/ci-e2-reduced.sh" "$D"
  exit
fi
if [[ "${TARGET:-}" == "e2b4d22macro" ]]; then
  for src in "$ROOT/im-results/agent8-coverage-contract/RootShift.lean" "$ROOT/im-results/agent50-weighted-tnf-pilot/SparseZipper.lean" "$ROOT/im-results/agent31-three-hole-tnf/SweepPumping.lean"; do
    m="$(basename "$src" .lean)"
    cp "$src" "$m.lean"
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  cp "$D/E2B4D22MacroCore.lean" .
  node "$D/e2b4-d22-macro.cjs" . | tee E2B4D22Macro.inventory.log
  for m in E2B4D22MacroCore E2B4D22MacroData; do
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  printf '%s\n' E2B4D22MacroCheck*.lean | xargs -P 4 -I {} bash -c 'set -euo pipefail; f="$1"; m="${f%.lean}"; lean -j1 -o "$m.olean" "$f" >"$m.log" 2>&1 || { cat "$m.log"; exit 1; }; echo "checked $m"' _ {}
  lean -j1 -o E2B4D22Macro.olean E2B4D22Macro.lean | tee E2B4D22Macro.log
  grep -E "never' depends on axioms: \\[propext, (Classical.choice, )?Quot.sound\\]" E2B4D22Macro.log
  if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" E2B4D22Macro*.log; then exit 1; fi
  mkdir -p /tmp/box11-e2-output
  cp E2B4D22Macro*.{lean,olean,log} RootShift.{lean,olean,log} SparseZipper.{lean,olean,log} SweepPumping.{lean,olean,log} /tmp/box11-e2-output/
  exit 0
fi
if [[ "${TARGET:-}" == "e2b4eight" ]]; then
  for src in "$ROOT/im-results/agent8-coverage-contract/RootShift.lean" "$ROOT/im-results/agent50-weighted-tnf-pilot/SparseZipper.lean" "$ROOT/im-results/agent31-three-hole-tnf/SweepPumping.lean"; do
    m="$(basename "$src" .lean)"
    cp "$src" "$m.lean"
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  cp "$D/E2B4EightSymbols.lean" .
  lean -j1 -o E2B4EightSymbols.olean E2B4EightSymbols.lean | tee E2B4EightSymbols.log
  grep -E "never' depends on axioms: \\[propext, (Classical.choice, )?Quot.sound\\]" E2B4EightSymbols.log
  if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" E2B4EightSymbols.log; then exit 1; fi
  mkdir -p /tmp/box11-e2-output
  cp E2B4EightSymbols.{lean,olean,log} RootShift.{lean,olean,log} SparseZipper.{lean,olean,log} SweepPumping.{lean,olean,log} /tmp/box11-e2-output/
  exit 0
fi
if [[ "${TARGET:-}" == "e2b20late" ]]; then
  for src in "$ROOT/im-results/agent8-coverage-contract/RootShift.lean" "$ROOT/im-results/agent50-weighted-tnf-pilot/SparseZipper.lean" "$ROOT/im-results/agent31-three-hole-tnf/SweepPumping.lean"; do
    m="$(basename "$src" .lean)"
    cp "$src" "$m.lean"
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  cp "$D/E2B20LateF1.lean" .
  lean -j1 -o E2B20LateF1.olean E2B20LateF1.lean | tee E2B20LateF1.log
  grep -E "scan_sound' depends on axioms: " E2B20LateF1.log
  if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" E2B20LateF1.log; then exit 1; fi
  cp "$D/E2B20LateF1Compressed.lean" .
  lean -j1 -o E2B20LateF1Compressed.olean E2B20LateF1Compressed.lean | tee E2B20LateF1Compressed.log
  if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" E2B20LateF1Compressed.log; then exit 1; fi
  cp "$D/E2B20LateF1Jumps.lean" .
  lean -j1 -o E2B20LateF1Jumps.olean E2B20LateF1Jumps.lean | tee E2B20LateF1Jumps.log
  node "$D/e2b20-late-f1-checkpoints.cjs" > E2B20LateF1Witness.lean
  cmp "$D/E2B20LateF1Witness.lean" E2B20LateF1Witness.lean
  lean -j1 -o E2B20LateF1Witness.olean E2B20LateF1Witness.lean | tee E2B20LateF1Witness.log
  grep -E "exact_first_hole.*depends on axioms:" E2B20LateF1Witness.log
  if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" E2B20LateF1Jumps.log E2B20LateF1Witness.log; then exit 1; fi
  node "$D/e2b20-late-f1.cjs" > E2B20LateF1.inventory.txt
  mkdir -p /tmp/box11-e2-output
  cp E2B20LateF1Witness.{lean,olean,log} E2B20LateF1Jumps.{lean,olean,log} E2B20LateF1Compressed.{lean,olean,log} E2B20LateF1.{lean,olean,log,inventory.txt} RootShift.{lean,olean,log} SparseZipper.{lean,olean,log} SweepPumping.{lean,olean,log} /tmp/box11-e2-output/
  exit 0
fi
if [[ "${TARGET:-}" == "e2b20counter" ]]; then
  for src in "$ROOT/im-results/agent8-coverage-contract/RootShift.lean" "$ROOT/im-results/agent50-weighted-tnf-pilot/SparseZipper.lean" "$ROOT/im-results/agent31-three-hole-tnf/SweepPumping.lean"; do
    m="$(basename "$src" .lean)"
    cp "$src" "$m.lean"
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  node "$D/e2b20-counter.cjs" > E2B20Counter.inventory.json
  cmp "$D/E2B20Counter.lean" E2B20Counter.lean
  lean -j1 -o E2B20Counter.olean E2B20Counter.lean | tee E2B20Counter.log
  cp "$D/E2B20CounterInvariant.lean" .
  lean -j1 -o E2B20CounterInvariant.olean E2B20CounterInvariant.lean | tee E2B20CounterInvariant.log
  grep -E "never' depends on axioms: \\[propext, (Classical.choice, )?Quot.sound\\]" E2B20CounterInvariant.log
  if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" E2B20Counter.log E2B20CounterInvariant.log; then exit 1; fi
  mkdir -p /tmp/box11-e2-output
  cp E2B20Counter.inventory.json E2B20Counter.{lean,olean,log} E2B20CounterInvariant.{lean,olean,log} RootShift.{lean,olean,log} SparseZipper.{lean,olean,log} SweepPumping.{lean,olean,log} /tmp/box11-e2-output/
  exit 0
fi
if [[ "${TARGET:-}" == "e2b4cycle" ]]; then
  for src in "$ROOT/im-results/agent8-coverage-contract/RootShift.lean" "$ROOT/im-results/agent50-weighted-tnf-pilot/SparseZipper.lean" "$ROOT/im-results/agent31-three-hole-tnf/SweepPumping.lean"; do
    m="$(basename "$src" .lean)"
    cp "$src" "$m.lean"
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  node "$D/e2b4-block-cycle.cjs" > E2B4BlockCycle.inventory.json
  cmp "$D/E2B4BlockCycle.lean" E2B4BlockCycle.lean
  lean -j1 -o E2B4BlockCycle.olean E2B4BlockCycle.lean | tee E2B4BlockCycle.log
  grep -E "never' depends on axioms: \\[propext, (Classical.choice, )?Quot.sound\\]" E2B4BlockCycle.log
  if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" E2B4BlockCycle.log; then exit 1; fi
  mkdir -p /tmp/box11-e2-output
  cp E2B4BlockCycle.inventory.json E2B4BlockCycle.{lean,olean,log} RootShift.{lean,olean,log} SparseZipper.{lean,olean,log} SweepPumping.{lean,olean,log} /tmp/box11-e2-output/
  exit 0
fi
if [[ "${TARGET:-}" == "e2b4pair" ]]; then
  for src in "$ROOT/im-results/agent8-coverage-contract/RootShift.lean" "$ROOT/im-results/agent50-weighted-tnf-pilot/SparseZipper.lean" "$ROOT/im-results/agent31-three-hole-tnf/SweepPumping.lean"; do
    m="$(basename "$src" .lean)"
    cp "$src" "$m.lean"
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  cp "$D/E2B4Pair.lean" .
  lean -j1 -o E2B4Pair.olean E2B4Pair.lean | tee E2B4Pair.log
  test "$(grep -Ec "never(13|5)' depends on axioms: \\[propext, (Classical.choice, )?Quot.sound\\]" E2B4Pair.log)" == 2
  if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" E2B4Pair.log; then exit 1; fi
  mkdir -p /tmp/box11-e2-output
  cp E2B4Pair.{lean,olean,log} RootShift.{lean,olean,log} SparseZipper.{lean,olean,log} SweepPumping.{lean,olean,log} /tmp/box11-e2-output/
  exit 0
fi
if [[ "${TARGET:-}" == "e2b24queue" ]]; then
  for src in "$ROOT/im-results/agent8-coverage-contract/RootShift.lean" "$ROOT/im-results/agent50-weighted-tnf-pilot/SparseZipper.lean" "$ROOT/im-results/agent31-three-hole-tnf/SweepPumping.lean"; do
    m="$(basename "$src" .lean)"
    cp "$src" "$m.lean"
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  cp "$D/E2B24QueueCore.lean" .
  lean -j1 -o E2B24QueueCore.olean E2B24QueueCore.lean | tee E2B24QueueCore.log
  cp "$D/E2B24Queue.lean" .
  lean -j1 -o E2B24Queue.olean E2B24Queue.lean | tee E2B24Queue.log
  test "$(grep -Ec "never(2|10)' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]" E2B24Queue.log)" == 2
  if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" E2B24QueueCore.log E2B24Queue.log; then exit 1; fi
  mkdir -p /tmp/box11-e2-output
  cp E2B24QueueCore.{lean,olean,log} E2B24Queue.{lean,olean,log} RootShift.{lean,olean,log} SparseZipper.{lean,olean,log} SweepPumping.{lean,olean,log} /tmp/box11-e2-output/
  exit 0
fi
if [[ "${TARGET:-}" == "e2b20growth" ]]; then
  for src in "$ROOT/im-results/agent8-coverage-contract/RootShift.lean" "$ROOT/im-results/agent50-weighted-tnf-pilot/SparseZipper.lean" "$ROOT/im-results/agent31-three-hole-tnf/SweepPumping.lean"; do
    m="$(basename "$src" .lean)"
    cp "$src" "$m.lean"
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  cp "$D/E2B20Growth.lean" .
  node "$D/e2b20-d9-growth.cjs" --lean > E2B20Growth.generated.lean
  cmp E2B20Growth.lean E2B20Growth.generated.lean
  lean -j1 -o E2B20Growth.olean E2B20Growth.lean | tee E2B20Growth.log
  grep -E "D9.never' depends on axioms: \\[propext, (Classical.choice, )?Quot.sound\\]" E2B20Growth.log
  if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' E2B20Growth.log; then exit 1; fi
  mkdir -p /tmp/box11-e2-output
  cp E2B20Growth.{lean,olean,log} RootShift.{lean,olean,log} SparseZipper.{lean,olean,log} SweepPumping.{lean,olean,log} /tmp/box11-e2-output/
  exit 0
fi
if [[ "${TARGET:-}" == "e2b4nested" ]]; then
  for src in "$ROOT/im-results/agent8-coverage-contract/RootShift.lean" "$ROOT/im-results/agent50-weighted-tnf-pilot/SparseZipper.lean" "$ROOT/im-results/agent31-three-hole-tnf/SweepPumping.lean"; do
    m="$(basename "$src" .lean)"
    cp "$src" "$m.lean"
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  cp "$D/E2B4Nested.lean" .
  lean -j1 -o E2B4Nested.olean E2B4Nested.lean | tee E2B4Nested.log
  test "$(grep -c "never' depends on axioms: " E2B4Nested.log)" == 3
  cp "$D/E2B4Growth.lean" .
  lean -j1 -o E2B4Growth.olean E2B4Growth.lean | tee E2B4Growth.log
  test "$(grep -Ec "Row(9|17).never' depends on axioms: \\[propext, (Classical.choice, )?Quot.sound\\]" E2B4Growth.log)" == 2
  if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' E2B4Growth.log; then exit 1; fi
  if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' E2B4Nested.log; then exit 1; fi
  mkdir -p /tmp/box11-e2-output
  cp E2B4Growth.{lean,olean,log} E2B4Nested.{lean,olean,log} RootShift.{lean,olean,log} SparseZipper.{lean,olean,log} SweepPumping.{lean,olean,log} /tmp/box11-e2-output/
  exit 0
fi
gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15177894575/zip" > /tmp/box11-zips/15177894575.zip
P="E${E}B$B"
if [[ ( "$E" == 4 && ( "$B" == 22 || "$B" == 21 || "$B" == 18 ) ) || ( "$E" == 2 && ( "$B" == 20 || "$B" == 24 ) ) ]]; then
  tar xzf "$ROOT/im-results/agent48-generic-block/source.tar.gz" -C "$WORK"
  sed -i '/^import FastThreeHoleAudit$/d' GenericSparseBlock.lean
  for m in GenericBlock GenericSparseBlock; do
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
fi
if [[ "$E" == 4 && ( "$B" == 1 || "$B" == 3 || "$B" == 12 || "$B" == 20 || "$B" == 14 || "$B" == 4 || "$B" == 21 || "$B" == 24 ) ]]; then
  for src in "$ROOT/im-results/agent8-coverage-contract/RootShift.lean" "$ROOT/im-results/agent50-weighted-tnf-pilot/SparseZipper.lean" "$ROOT/im-results/agent31-three-hole-tnf/SweepPumping.lean"; do
    m="$(basename "$src" .lean)"
    cp "$src" "$m.lean"
    lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  done
  if [[ "${TARGET:-}" == "e4b2index8" ]]; then
    node "$D/verify-e4b2-index8.cjs" | tee E4B2Index8-check.log
    cp "$D/E4B2Index8.lean" "$D/E4B2Index8Macros.lean" "$D/E4B2Index8Clock.lean" "$D/E4B2Index8Root.lean" "$D/E4B2Index8Cover.lean" "$D/E4B2Counter.lean" "$D/E4B2CounterMacros.lean" "$D/E4B2CounterClock.lean" "$D/E4B2CounterBound.lean" "$D/E4B2CounterRoot.lean" .
    lean -j1 -o E4B2Index8.olean E4B2Index8.lean | tee E4B2Index8.log
    lean -j1 -o E4B2Index8Macros.olean E4B2Index8Macros.lean | tee E4B2Index8Macros.log
    lean -j1 -o E4B2Index8Clock.olean E4B2Index8Clock.lean | tee E4B2Index8Clock.log
    lean -j1 -o E4B2Index8Root.olean E4B2Index8Root.lean | tee E4B2Index8Root.log
    lean -j1 -o E4B2Index8Cover.olean E4B2Index8Cover.lean | tee E4B2Index8Cover.log
    lean -j1 -o E4B2Counter.olean E4B2Counter.lean | tee E4B2Counter.log
    lean -j1 -o E4B2CounterMacros.olean E4B2CounterMacros.lean | tee E4B2CounterMacros.log
    lean -j1 -o E4B2CounterClock.olean E4B2CounterClock.lean | tee E4B2CounterClock.log
    lean -j1 -o E4B2CounterBound.olean E4B2CounterBound.lean | tee E4B2CounterBound.log
    lean -j1 -o E4B2CounterRoot.olean E4B2CounterRoot.lean | tee E4B2CounterRoot.log
    if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' E4B2Index8*.log E4B2Counter*.log; then exit 1; fi
    mkdir -p /tmp/box11-e2-output
    cp E4B2Index8.{lean,olean,log} E4B2Index8Macros.{lean,olean,log} E4B2Index8Clock.{lean,olean,log} E4B2Index8Root.{lean,olean,log} E4B2Index8Cover.{lean,olean,log} E4B2Counter.{lean,olean,log} E4B2CounterMacros.{lean,olean,log} E4B2CounterClock.{lean,olean,log} E4B2CounterBound.{lean,olean,log} E4B2CounterRoot.{lean,olean,log} E4B2Index8-check.log /tmp/box11-e2-output/
    exit 0
  elif [[ "${TARGET:-}" == "e4b2counter" ]]; then
    cp "$D/E4B2Counter.lean" .
    lean -j1 -o E4B2Counter.olean E4B2Counter.lean | tee E4B2Counter.log
    mkdir -p /tmp/box11-e2-output
    cp E4B2Counter.{lean,olean,log} /tmp/box11-e2-output/
    exit 0
  elif [[ "${TARGET:-}" == "e4b4nested" ]]; then
    cp "$D/E4B4Nested.lean" .
    lean -j1 -o E4B4Nested.olean E4B4Nested.lean | tee E4B4Nested.log
    grep -E "never' depends on axioms: \\[propext, (Classical.choice, )?Quot.sound\\]" E4B4Nested.log
    mkdir -p /tmp/box11-e2-output
    cp E4B4Nested.{lean,olean,log} /tmp/box11-e2-output/
    exit 0
  elif [[ "$B" == 21 ]]; then
    : # Nested source bank is unpacked and compiled by the fixed recipe generator.
  elif [[ "$B" == 14 ]]; then
    cp "$D/E4B14Sweep.lean" .
    python3 "$D/emit-multisweep.py" "$D/e4b14-multisweep.json" E4B14MultiSweep.lean
  else
    if [[ "$B" == 4 ]]; then cp "$D/E4B4Nested.lean" .; fi
    python3 "$D/emit-multisweep.py" "$D/e4b${B}-multisweep.json" "${P}Sweep.lean" --branch "$B"
  fi
fi
if [[ "$E" == 4 && ( "$B" == 1 || "$B" == 3 || "$B" == 12 || "$B" == 20 || "$B" == 19 || "$B" == 23 || "$B" == 22 || "$B" == 21 || "$B" == 18 || "$B" == 8 || "$B" == 10 || "$B" == 16 || "$B" == 13 || "$B" == 14 || "$B" == 15 || "$B" == 17 || "$B" == 4 || "$B" == 2 || "$B" == 24 ) ]]; then
  if [[ "${TARGET:-}" == "e4b24split" || "${TARGET:-}" == "e4b18split" || "${TARGET:-}" == "e4b22split" ]]; then
    [[ "${TARGET}" == "e4b${B}split" ]]
    python3 "$D/reproduce-e4b16.py" --branch "$B" --oneRA-zip /tmp/box11-zips/15177894575.zip --compile --stop-after-hard | tee "${P}Prepare.log"
    bash "$D/ci-e4-b24-split.sh" package
    exit 0
  fi
  python3 "$D/reproduce-e4b16.py" --branch "$B" --oneRA-zip /tmp/box11-zips/15177894575.zip --compile | tee "${P}Cover.log"
elif [[ "$E" == 2 && ( "$B" == 4 || "$B" == 20 || "$B" == 24 ) ]]; then
  if [[ "$B" == 4 ]]; then
    z="/tmp/box11-zips/15675626058.zip"
    gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15675626058/zip" > "$z"
    echo "ff2e6e0c5601ccb2f43609b867290d092004a1b8387ba90055591fe161c09e60  $z" | sha256sum -c -
    unzip -qo "$z" -d "$WORK"
  fi
  python3 "$D/reproduce-e2-conditional.py" --branch "$B" --oneRA-zip /tmp/box11-zips/15177894575.zip | tee "${P}Prepare.log"
  bash "$D/ci-e4-b24-split.sh" package
  exit 0
elif [[ "$E" == 2 && "$B" == 22 ]]; then
  python3 "$D/reproduce-e2b22.py" --oneRA-zip /tmp/box11-zips/15177894575.zip --stop-after-hard | tee "${P}Prepare.log"
  bash "$D/ci-e4-b24-split.sh" package
  exit 0
elif [[ "$E" == 2 ]]; then
  python3 "$D/reproduce-e2-additional.py" "$B" --oneRA-zip /tmp/box11-zips/15177894575.zip --compile | tee "${P}Cover.log"
else
  echo "unsupported branch E=$E B=$B" >&2
  exit 2
fi
if [[ "${TARGET:-}" == "e4b2partial" || "${TARGET:-}" == "e4b24partial" || "${TARGET:-}" == "e4b24split" ]]; then
  grep -F "source_weighted_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]" "${P}Cover.log"
else
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "${P}Cover.log"
fi
mkdir -p /tmp/box11-e2-output
tar czf "/tmp/box11-e2-output/${P}.tar.gz" "${P}"*.lean "${P}"*.olean "${P}Cover.log" Box11Core.{lean,olean} Box11BranchCore.{lean,olean} Box11Join.{lean,olean} OneRASparse*.lean OneRASparse*.olean
cp "${P}Cover.log" /tmp/box11-e2-output/
if [[ "${TARGET:-}" == "e4b2partial" || "${TARGET:-}" == "e4b24partial" || "${TARGET:-}" == "e4b24split" ]]; then
  tar czf "/tmp/box11-e2-output/${P}-conditional-deps.tar.gz" Box11Conditional.{lean,olean,log}
fi

if [[ "$E" == 4 && ( "$B" == 1 || "$B" == 3 || "$B" == 12 || "$B" == 20 || "$B" == 14 || "$B" == 4 || "$B" == 21 || "$B" == 24 ) ]]; then
  tar czf "/tmp/box11-e2-output/${P}-sweep-deps.tar.gz" RootShift.{lean,olean,log} SparseZipper.{lean,olean,log} SweepPumping.{lean,olean,log}
fi

if [[ "$E" == 4 && ( "$B" == 22 || "$B" == 21 || "$B" == 18 ) ]]; then
  tar czf "/tmp/box11-e2-output/${P}-generic-deps.tar.gz" Generic{Block,SparseBlock}.{lean,olean,log}
fi
