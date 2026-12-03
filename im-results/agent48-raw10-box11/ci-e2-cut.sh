#!/usr/bin/env bash
# Reuse the seven accepted branch closures; no branch search or recompilation.
set -euo pipefail
D="$1"
mkdir -p hosted-e2 /tmp/box11-e2-output
while read -r b id hash; do
  z="/tmp/box11-zips/$id.zip"
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$z"
  echo "$hash  $z" | sha256sum -c -
  dir="$PWD/hosted-e2/B$b"
  mkdir -p "$dir"
  unzip -p "$z" "E2B$b.tar.gz" | tar xz -C "$dir"
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$dir/E2B${b}Cover.log"
  export LEAN_PATH="$LEAN_PATH:$dir"
done <<'ARTIFACTS'
3 15300919610 7ceb33289f56d1683781f08d293ce502ba3fe754f0474488bc01f5f9bbe3ed3b
8 15301726874 97ff1d7c3c5427df6babb5859a650dde16b8ab7e5893fd84c1606d0322c0448a
12 15301617896 a439c07b3859f868b8f623a522f4356b83f87b4055a2108f0d30b42d295994fa
16 15302253033 c2f9b0c74fdd1bdfefbe6a1e010d052ca61f664dfe734a6ee468a1dfe9b6ab76
18 15303215441 149bf1ffc407eed6419323d21674f59d6c0842e9ea93b4aaa899803b768802f5
19 15301504400 849d013f8f2e6fc673a5635b81663d77cd75a846fdfa09b864c3f72449e64b37
23 15303200494 a45031587db9a31b15fca8113fc420e2e59dc78ed18e0a4bb71f87475fc7b2bb
ARTIFACTS
cp "$D"/{Box11E2Sweep.lean,Box11E2HostedCut.lean} .
lean -j1 -o Box11E2Sweep.olean Box11E2Sweep.lean
lean -j1 -o Box11E2HostedCut.olean Box11E2HostedCut.lean | tee Box11E2HostedCut.log
grep -F "cut' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2HostedCut.log
tar czf /tmp/box11-e2-output/E2HostedCut.tar.gz Box11E2Sweep.{lean,olean} Box11E2HostedCut.{lean,olean,log} Box11Core.{lean,olean} Box11BranchCore.{lean,olean}
cp Box11E2HostedCut.log /tmp/box11-e2-output/

if [[ "${TARGET:-}" == e2extend || "${TARGET:-}" == e2b22extend || "${TARGET:-}" == e2triple ]]; then
  while read -r b id hash; do
    z="/tmp/box11-zips/$id.zip"
    gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$z"
    echo "$hash  $z" | sha256sum -c -
    dir="$PWD/hosted-e2/B$b"
    mkdir -p "$dir"
    unzip -p "$z" "E2B$b.tar.gz" | tar xz -C "$dir"
    grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$dir/E2B${b}Cover.log"
    export LEAN_PATH="$LEAN_PATH:$dir"
  done <<'ARTIFACTS'
14 15672399866 b69d0d045d2ef709c8ab8dbb86ae3d409873f0aa0221834c9800b546648ee777
15 15673438455 a7c1caae1a5e86b6149296cee0a0dbb73d923b2d3e525ffbd5b3cdf2a4a5f74e
17 15673564696 26f74004de1500ea80bf18118013622f23c81487b9320c6888814f3eb9074660
21 15674290234 4850f79a1aadd6d5e129291260f8b258590c741de89c2759d4b2702038470694
ARTIFACTS
  cp "$D/Box11E2Extend.lean" .
  lean -j1 -o Box11E2Extend.olean Box11E2Extend.lean | tee Box11E2Extend.log
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2Extend.log
  if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' Box11E2Extend.log; then exit 1; fi
  tar czf /tmp/box11-e2-output/E2Extend.tar.gz Box11E2Extend.{lean,olean,log}
  cp Box11E2Extend.log /tmp/box11-e2-output/
fi

if [[ "${TARGET:-}" == e2b22extend || "${TARGET:-}" == e2triple ]]; then
  z="/tmp/box11-zips/15673074738.zip"
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15673074738/zip" > "$z"
  echo "e979b5e0c3a08264370e259bbd0e4c026bf02f843ee71625840b00ff041e6ca6  $z" | sha256sum -c -
  dir="$PWD/hosted-e2/B22"
  mkdir -p "$dir"
  unzip -p "$z" E2B22.tar.gz | tar xz -C "$dir"
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$dir/E2B22Cover.log"
  export LEAN_PATH="$LEAN_PATH:$dir"
  cp "$D/Box11E2B22Extend.lean" .
  lean -j1 -o Box11E2B22Extend.olean Box11E2B22Extend.lean | tee Box11E2B22Extend.log
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2B22Extend.log
  tar czf /tmp/box11-e2-output/E2B22Extend.tar.gz Box11E2B22Extend.{lean,olean,log}
  cp Box11E2B22Extend.log /tmp/box11-e2-output/
fi

if [[ "${TARGET:-}" == e2triple ]]; then
  while read -r b id hash; do
    z="/tmp/box11-zips/$id.zip"
    gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$z"
    echo "$hash  $z" | sha256sum -c -
    dir="$PWD/hosted-e2/B$b"
    mkdir -p "$dir"
    unzip -p "$z" "E2B$b.tar.gz" | tar xz -C "$dir"
    grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$dir/E2B${b}Cover.log"
    export LEAN_PATH="$LEAN_PATH:$dir"
  done <<'ARTIFACTS'
1 15674846341 a85c39d87cea7e8fa85099d5943a9324ca8e0fd010b13411aa8f33bb4388f1c7
13 15674916788 0407b026f8d42f2bb6ad6676a27dbd8f9fe580788094805a1ce973c7c7a1ec11
ARTIFACTS
  cp "$D/Box11E2Triple.lean" .
  lean -j1 -o Box11E2Triple.olean Box11E2Triple.lean | tee Box11E2Triple.log
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E2Triple.log
  tar czf /tmp/box11-e2-output/E2Triple.tar.gz Box11E2Triple.{lean,olean,log}
  cp Box11E2Triple.log /tmp/box11-e2-output/
fi
