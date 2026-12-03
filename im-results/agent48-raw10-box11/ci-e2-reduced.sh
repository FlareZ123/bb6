#!/usr/bin/env bash
# Receiving roots only: no rediscovery, no leaf recompilation.
set -euo pipefail
D="$1"
mkdir -p hosted-e2-reduced /tmp/box11-e2-output
if [[ "${TARGET:-}" == e2parent || "${TARGET:-}" == e2pairparent || "${TARGET:-}" == e2eightparent || "${TARGET:-}" == e2cycleparent || "${TARGET:-}" == e2counterparent || "${TARGET:-}" == e2lateparent || "${TARGET:-}" == e2d22parent ]]; then
  id=15708736482
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "/tmp/box11-zips/$id.zip"
  echo "45720cdcf348cf9c0d0acf1f674a9dc2ac04cfacfdeacd11cdfb16c99825a523  /tmp/box11-zips/$id.zip" | sha256sum -c -
fi
while read -r b id hash growthid growthhash; do
  dir="$PWD/hosted-e2-reduced/B$b"
  mkdir -p "$dir"
  for pair in "$id:$hash" "$growthid:$growthhash"; do
    a="${pair%:*}"; h="${pair#*:}"; z="/tmp/box11-zips/$a.zip"
    gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$a/zip" > "$z"
    echo "$h  $z" | sha256sum -c -
  done
  z="/tmp/box11-zips/$id.zip"
  unzip -p "$z" "E2B$b.tar.gz" | tar xz -C "$dir"
  unzip -p "$z" "E2B$b-conditional-deps.tar.gz" | tar xz -C "$dir"
  if unzip -Z1 "$z" | grep -Fxq "E2B$b-generic-deps.tar.gz"; then
    unzip -p "$z" "E2B$b-generic-deps.tar.gz" | tar xz -C "$dir"
  fi
  if unzip -Z1 "$z" | grep -Fxq "E2B$b-sweep-deps.tar.gz"; then
    unzip -p "$z" "E2B$b-sweep-deps.tar.gz" | tar xz -C "$dir"
  fi
  unzip -qo "/tmp/box11-zips/$growthid.zip" -d "$dir"
  grep -F "source_weighted_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]" "$dir/E2B${b}Cover.log"
  if [[ "${TARGET:-}" == e2parent || "${TARGET:-}" == e2pairparent || "${TARGET:-}" == e2eightparent || "${TARGET:-}" == e2cycleparent || "${TARGET:-}" == e2counterparent || "${TARGET:-}" == e2lateparent || "${TARGET:-}" == e2d22parent ]]; then
    unzip -p /tmp/box11-zips/15708736482.zip "E2B${b}Reduced.tar.gz" | tar xz -C "$dir"
    continue
  fi
  cp "$D/E2B${b}Reduced.lean" "$dir/"
  (cd "$dir"; export LEAN_PATH="$dir:$LEAN_PATH"; lean -j1 -o "E2B${b}Reduced.olean" "E2B${b}Reduced.lean" | tee "E2B${b}Reduced.log")
  grep -E "source_weighted' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]" "$dir/E2B${b}Reduced.log"
  if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$dir/E2B${b}Reduced.log"; then exit 1; fi
  tar czf "/tmp/box11-e2-output/E2B${b}Reduced.tar.gz" -C "$dir" "E2B${b}Reduced.lean" "E2B${b}Reduced.olean" "E2B${b}Reduced.log"
  cp "$dir/E2B${b}Reduced.log" /tmp/box11-e2-output/
done <<'ARTIFACTS'
4 15678047220 ca100315dbfce3db90f427b7d71083cd0a1d42392dbd3a1a51cd9152eccaa087 15688218693 bddd1c2a84badd042e29f651460c7e3791b5a81c8f9e7e69e0a5effe2e2daa15
20 15677178467 f73bdc0662bca930b589ad28f16545d59353ccb17fdf79d1b3340e6d7789981b 15707831251 d6ed67ee2fcc81fe2b7952b168c42a70498bd0409d434a94e1700955158713a1
24 15678357195 f22708f71c5262571fed8637c7e6eee777454ef630e313ac0650ec59ca61a633 15707434209 2224192a221042610b87d79440f8caaf1ff68638a962a804e6610789c1b40846
ARTIFACTS

if [[ "${TARGET:-}" == e2parent || "${TARGET:-}" == e2pairparent || "${TARGET:-}" == e2eightparent || "${TARGET:-}" == e2cycleparent || "${TARGET:-}" == e2counterparent || "${TARGET:-}" == e2lateparent || "${TARGET:-}" == e2d22parent ]]; then
  # The old branch dependencies have not changed. Reassemble only their
  # small parent modules, then check the new common-bound theorem.
  TARGET=e2triple bash "$D/ci-e2-cut.sh" "$D"
  for dir in "$PWD"/hosted-e2/B* "$PWD"/hosted-e2-reduced/B*; do
    export LEAN_PATH="$LEAN_PATH:$dir"
  done
  if [[ "${TARGET:-}" == e2pairparent || "${TARGET:-}" == e2eightparent || "${TARGET:-}" == e2cycleparent || "${TARGET:-}" == e2counterparent || "${TARGET:-}" == e2lateparent || "${TARGET:-}" == e2d22parent ]]; then
    for spec in "15708104512:2dbc53ebf1a7cce9b9b2b052fffc9aa9589c2804c300d2101f9f9a29d291221a" "15708973708:1c9304614e85352d8a7cc493d324ff11854c9ca4d478e2d4adaa9a6000a43888"; do
      id="${spec%:*}"; hash="${spec#*:}"; z="/tmp/box11-zips/$id.zip"
      gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$z"
      echo "$hash  $z" | sha256sum -c -
    done
    unzip -jo /tmp/box11-zips/15708104512.zip "Box11E2Reduced.*" -d "$PWD"
    unzip -jo /tmp/box11-zips/15708973708.zip "E2B4Pair.*" -d "$PWD"
    grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2Reduced.log
    if [[ "${TARGET:-}" == e2eightparent || "${TARGET:-}" == e2cycleparent || "${TARGET:-}" == e2counterparent || "${TARGET:-}" == e2lateparent || "${TARGET:-}" == e2d22parent ]]; then
      for spec in "15710113176:f736f9d24891f7697c107bd575115e4841b965d598f71dbab03fffb3ee8a2375" "15710962035:0782f1c1c5d2da3aed80354ad08e9d1832de1085f6383f119ef735b6128203ad"; do
        id="${spec%:*}"; hash="${spec#*:}"; z="/tmp/box11-zips/$id.zip"
        gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$z"
        echo "$hash  $z" | sha256sum -c -
      done
      unzip -jo /tmp/box11-zips/15710113176.zip "Box11E2ReducedPair.*" -d "$PWD"
      unzip -jo /tmp/box11-zips/15710962035.zip "E2B4EightSymbols.*" -d "$PWD"
      grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2ReducedPair.log
      cp "$D/Box11E2ReducedEight.lean" .
      lean -j1 -o Box11E2ReducedEight.olean Box11E2ReducedEight.lean | tee Box11E2ReducedEight.log
      grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2ReducedEight.log
      if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" Box11E2ReducedEight.log; then exit 1; fi
      cp Box11E2ReducedEight.{lean,olean,log} /tmp/box11-e2-output/
      if [[ "${TARGET:-}" == e2cycleparent || "${TARGET:-}" == e2counterparent || "${TARGET:-}" == e2lateparent || "${TARGET:-}" == e2d22parent ]]; then
        z="/tmp/box11-zips/15755326754.zip"
        gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15755326754/zip" > "$z"
        echo "b26b26cbec88c83b4eede22cc3e29b6488c5045ebdd183380e6865cbe1a9f87d  $z" | sha256sum -c -
        unzip -jo "$z" "E2B4BlockCycle.*" -d "$PWD"
        cp "$D/Box11E2ReducedCycle.lean" .
        lean -j1 -o Box11E2ReducedCycle.olean Box11E2ReducedCycle.lean | tee Box11E2ReducedCycle.log
        grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2ReducedCycle.log
        if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" Box11E2ReducedCycle.log; then exit 1; fi
        cp Box11E2ReducedCycle.{lean,olean,log} /tmp/box11-e2-output/
        if [[ "${TARGET:-}" == e2counterparent || "${TARGET:-}" == e2lateparent || "${TARGET:-}" == e2d22parent ]]; then
          z="/tmp/box11-zips/15756982063.zip"
          gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15756982063/zip" > "$z"
          echo "8793dd33b0d3b423931c47148c088aed3e959646abc0025861fed956c11c645b  $z" | sha256sum -c -
          unzip -jo "$z" "E2B20Counter.olean" "E2B20CounterInvariant.olean" -d "$PWD"
          cp "$D/Box11E2ReducedCounter.lean" .
          lean -j1 -o Box11E2ReducedCounter.olean Box11E2ReducedCounter.lean | tee Box11E2ReducedCounter.log
          grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2ReducedCounter.log
          if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" Box11E2ReducedCounter.log; then exit 1; fi
          cp Box11E2ReducedCounter.{lean,olean,log} /tmp/box11-e2-output/
          if [[ "${TARGET:-}" == e2lateparent || "${TARGET:-}" == e2d22parent ]]; then
            # Reuse the accepted compressed witness; do not replay 19049 resets.
            z="/tmp/box11-zips/15757739074.zip"
            gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15757739074/zip" > "$z"
            echo "b5b218edecd3c0e33e070e18df07bef4b74009326ae264cfbe3bce70b096669e  $z" | sha256sum -c -
            mkdir -p accepted-late-f1
            unzip -qo "$z" -d accepted-late-f1
            for mod in E2B20LateF1 E2B20LateF1Compressed E2B20LateF1Jumps E2B20LateF1Witness; do
              cmp "$D/$mod.lean" "accepted-late-f1/$mod.lean"
              cp "accepted-late-f1/$mod.olean" .
            done
            grep -E "exact_first_hole.*depends on axioms:" accepted-late-f1/E2B20LateF1Witness.log
            if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' accepted-late-f1/*.log; then exit 1; fi
            # Match the checked witness dependency modules to the same source.
            for mod in RootShift SparseZipper SweepPumping; do
              cp "accepted-late-f1/$mod.olean" .
            done
            for mod in E2B20LateF1Weighted Box11E2ReducedLate; do
              cp "$D/$mod.lean" .
              lean -j1 -o "$mod.olean" "$mod.lean" | tee "$mod.log"
              if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$mod.log"; then exit 1; fi
              cp "$mod".{lean,olean,log} /tmp/box11-e2-output/
            done
            grep -E "weighted' depends on axioms: \\[propext, (Classical.choice, )?Quot.sound\\]" E2B20LateF1Weighted.log
            grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2ReducedLate.log
            if [[ "${TARGET:-}" == e2d22parent ]]; then
              z="/tmp/box11-zips/15765660932.zip"
              gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15765660932/zip" > "$z"
              echo "94755464fda59134a6de523975c4446a84dca5581fe7fd5a47a874c363141f92  $z" | sha256sum -c -
              mkdir -p accepted-d22
              unzip -qo "$z" -d accepted-d22
              cmp "$D/E2B4D22MacroCore.lean" accepted-d22/E2B4D22MacroCore.lean
              grep -E "never' depends on axioms: \\[propext, (Classical.choice, )?Quot.sound\\]" accepted-d22/E2B4D22Macro.log
              if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' accepted-d22/*.log; then exit 1; fi
              cp accepted-d22/E2B4D22Macro*.olean .
              cp "$D/Box11E2ReducedD22.lean" .
              lean -j1 -o Box11E2ReducedD22.olean Box11E2ReducedD22.lean | tee Box11E2ReducedD22.log
              grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2ReducedD22.log
              if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' Box11E2ReducedD22.log; then exit 1; fi
              cp Box11E2ReducedD22.{lean,olean,log} /tmp/box11-e2-output/
            fi
          fi
        fi
      fi
      exit 0
    fi
    cp "$D/Box11E2ReducedPair.lean" .
    lean -j1 -o Box11E2ReducedPair.olean Box11E2ReducedPair.lean | tee Box11E2ReducedPair.log
    grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2ReducedPair.log
    if grep -E "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" Box11E2ReducedPair.log; then exit 1; fi
    cp Box11E2ReducedPair.{lean,olean,log} /tmp/box11-e2-output/
    exit 0
  fi
  cp "$D/Box11E2Reduced.lean" .
  lean -j1 -o Box11E2Reduced.olean Box11E2Reduced.lean | tee Box11E2Reduced.log
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2Reduced.log
  if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' Box11E2Reduced.log; then exit 1; fi
  cp Box11E2Reduced.{lean,olean,log} /tmp/box11-e2-output/
fi
