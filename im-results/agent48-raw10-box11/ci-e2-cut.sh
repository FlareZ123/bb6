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
