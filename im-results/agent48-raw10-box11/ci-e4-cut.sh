#!/usr/bin/env bash
# Join the five source-accepted E0=4 branch Covers through the exact Box11 cut.
set -euo pipefail
: "${GH_TOKEN:?GitHub Actions token}"
ROOT="$(pwd)"
D="$ROOT/im-results/agent48-raw10-box11"
WORK=/tmp/box11-e4-cut
Z=/tmp/box11-e4-zips
mkdir -p "$WORK/deps" "$WORK/hosted" "$Z"

# Reconstruct the exact upstream objects used by the branch gates.
gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15158192432/zip" > "$Z/15158192432.zip"
gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15250836225/zip" > "$Z/15250836225.zip"
printf '%s\n' \
  '783b0daa58f8d42e6bc49bb29b6cb743b70acc6070337faa2686aa02379c55e9  /tmp/box11-e4-zips/15158192432.zip' \
  'bf8ed92ad5dc8a2ef10c0c86df6602c82afcf027d2cf149ff960239ef5b33706  /tmp/box11-e4-zips/15250836225.zip' | sha256sum -c -
gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15250282903/zip" > "$Z/15250282903.zip"
printf '%s  %s\n' 'bf4105fe7d0cb4eb2351a805202080a8e59da59a2f248128835b57681d9db0e8' "$Z/15250282903.zip" | sha256sum -c -
unzip -q "$Z/15158192432.zip" -d "$WORK/deps"
unzip -p "$Z/15250836225.zip" | tar xz -C "$WORK"
mkdir -p "$WORK/tree"
unzip -q "$Z/15250282903.zip" -d "$WORK/tree"

fetch_branch() {
  local b="$1" id="$2" digest="$3"
  local zip="$Z/E4B${b}.zip" dir="$WORK/hosted/B${b}"
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$zip"
  printf '%s  %s\n' "$digest" "$zip" | sha256sum -c -
  mkdir -p "$dir"
  unzip -p "$zip" "E4B$b.tar.gz" | tar xz -C "$dir"
  grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$dir/E4B${b}Cover.log"
}

# These three artifacts were independently source-audited in run 46256354031.
fetch_branch 13 15308933516 5ad0cf257f5487d13bdd1c6828f0b1f568a15d46bdd9c5c5f7cb99418c226ecc
fetch_branch 15 15309467689 157d7914092dabcbb16eae4145c75386578bc3613abde7a3f173af6b0f435d9a
fetch_branch 16 15308433411 fbb452e3bfa553f82f7e3e64555467484f6ffc57f00f1015be4b655ad48cd717

# B1: source-accepted fixed recipe gate.
B1_RUN=46330884296
gh api "repos/$GITHUB_REPOSITORY/actions/runs/$B1_RUN" > "$Z/b1-run.json"
jq -e '.status == "completed" and .conclusion == "success" and .head_sha == "9d2fab7b4dfda2b86652786273b74656701bdc2e"' "$Z/b1-run.json" >/dev/null
fetch_branch 1 15337599766 9aa90d372316a492dc4f8a0d25c0f9fd2ef03f7e3041ef16d846b51cc0e7fd84
unzip -p "$Z/E4B1.zip" E4B1-sweep-deps.tar.gz | tar xz -C "$WORK/hosted/B1"

# B3: source-accepted fixed recipe gate.
B3_RUN=46330888592
gh api "repos/$GITHUB_REPOSITORY/actions/runs/$B3_RUN" > "$Z/b3-run.json"
jq -e '.status == "completed" and .conclusion == "success" and .head_sha == "9d2fab7b4dfda2b86652786273b74656701bdc2e"' "$Z/b3-run.json" >/dev/null
fetch_branch 3 15339085443 301f9facd268e25a1dd2e238dd3a0fb31642c5395f6b4141f6f790400c505a3b
unzip -p "$Z/E4B3.zip" E4B3-sweep-deps.tar.gz | tar xz -C "$WORK/hosted/B3"

# B10: source-accepted fixed recipe gate.
B10_RUN=46330572816
gh api "repos/$GITHUB_REPOSITORY/actions/runs/$B10_RUN" > "$Z/b10-run.json"
jq -e '.status == "completed" and .conclusion == "success" and .head_sha == "a7e288dbaf1b1b00a4dc604013beca6d2698b43d"' "$Z/b10-run.json" >/dev/null
fetch_branch 10 15338606255 987c78638a9217e0af6cb73ae0f95b5fd7fd4dee0e82fadbc168953324aab564

# B14 contains arbitrary-tail sweep proofs and their extra source dependencies.
B14_RUN=46322383929
gh api "repos/$GITHUB_REPOSITORY/actions/runs/$B14_RUN" > "$Z/b14-run.json"
jq -e '.status == "completed" and .conclusion == "success" and .head_sha == "f2b52967a7748bfab29bece4442da1173341f762"' "$Z/b14-run.json" >/dev/null
fetch_branch 14 15335525774 c1ee58239a062ed9f8945c4d9f73543b2132cf5345da90c850dbcaa41d26430e
unzip -p "$Z/E4B14.zip" E4B14-sweep-deps.tar.gz | tar xz -C "$WORK/hosted/B14"

# B17 is pinned to the exact dispatched source run and accepted artifact identity.
B17_RUN=46270606631
gh api "repos/$GITHUB_REPOSITORY/actions/runs/$B17_RUN" > "$Z/b17-run.json"
jq -e '.status == "completed" and .conclusion == "success" and .head_sha == "71f81eaea9138efd3eae3e0da071033a88dfd4d4"' "$Z/b17-run.json" >/dev/null
B17_ID=15313859527
B17_DIGEST=sha256:59d5159c3eca1f1aa31daaf57d9963e9d92b3aa8b3a2763992be3baf5cd15f2d
gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$B17_ID/zip" > "$Z/E4B17.zip"
[[ "sha256:$(sha256sum "$Z/E4B17.zip" | cut -d' ' -f1)" == "$B17_DIGEST" ]]
mkdir -p "$WORK/hosted/B17"
unzip -p "$Z/E4B17.zip" "E4B17.tar.gz" | tar xz -C "$WORK/hosted/B17"
grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "$WORK/hosted/B17/E4B17Cover.log"

# Reuse the exact accepted predecessor closure; do not rebuild its tree.
if [[ "${E4_EXTENSION:-0}" == 1 ]]; then
  PREV_RUN=46333398645
  gh api "repos/$GITHUB_REPOSITORY/actions/runs/$PREV_RUN" > "$Z/e4-prev-run.json"
  jq -e '.status == "completed" and .conclusion == "success" and .head_sha == "9339334dc569f3ebf3111d1d2147737e73cdaad8"' "$Z/e4-prev-run.json" >/dev/null
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15339447026/zip" > "$Z/e4-prev.zip"
  printf '%s  %s\n' '06ab977e55695cfd316b5d1f0d5e9e8ef278b833c5982c44612cd2a3485706c3' "$Z/e4-prev.zip" | sha256sum -c -
  unzip -p "$Z/e4-prev.zip" Box11E4HostedCut.tar.gz | tar xz -C "$WORK"
  grep -F "source_branch_sound_e4' depends on axioms: [propext, Classical.choice, Quot.sound]" "$WORK/Box11E4Lift.log"
  for row in '12 46331236923 10cc5e62f952f726ce84ae68b2b9123b9022111f 15338684037 794ae69d2ff6a01a4684fb533034164072083099afc78c15c493d35d33b71adf' \
             '19 46331855382 4fe28e9745f196b053de87d67fccc60ce1515faf 15338843588 2b17f6d5334aef6385fc275a89d15158bfce3fad117959bec07d8eb5d402f998' \
             '20 46333235504 fb47e8fa88536a2b47f697c0255d7306e6e18fe4 15341094662 07677ce5366163c7f2a9573f2026ac63e0fe7ab0502824ac554c05eb274ec584' \
             '23 46502967464 2c933677f17ea8fb9c5bc551833000e72a10bf59 15421840427 7550879765e88f5ffd5930ebcb8246ec428eadf8adfed9c9746dd5a64121bca0'; do
    read -r b run rev id digest <<< "$row"
    gh api "repos/$GITHUB_REPOSITORY/actions/runs/$run" > "$Z/b${b}-run.json"
    jq -e --arg rev "$rev" '.status == "completed" and .conclusion == "success" and .head_sha == $rev' "$Z/b${b}-run.json" >/dev/null
    fetch_branch "$b" "$id" "$digest"
    if [[ "$b" == 12 || "$b" == 20 ]]; then
      unzip -p "$Z/E4B$b.zip" "E4B$b-sweep-deps.tar.gz" | tar xz -C "$WORK/hosted/B$b"
    fi
  done
  cp "$D/Box11E4Extend.lean" "$WORK/"
  cp "$D/Box11E4Replace.lean" "$WORK/"
  export LEAN_PATH="$WORK:$WORK/tree:$WORK/deps/tmp/a49-raw10-box6-probe:$WORK/deps/tmp/a49-box6-proof:$WORK/hosted/B1:$WORK/hosted/B3:$WORK/hosted/B10:$WORK/hosted/B13:$WORK/hosted/B14:$WORK/hosted/B15:$WORK/hosted/B16:$WORK/hosted/B17:$WORK/hosted/B12:$WORK/hosted/B19:$WORK/hosted/B20:$WORK/hosted/B23"
  cd "$WORK"
  lean --version
  if [[ "${E4_COUNTER_EXTEND:-0}" == 1 ]]; then
    source "$D/recover-e4-counter-extend.sh"
    exit 0
  fi
  if [[ "${E4_REPLACE:-0}" == 1 ]]; then
    gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15420084032/zip" > "$Z/e4-ext.zip"
    printf '%s  %s\n' 'a6d4c0daa82d62d91ba5512b5c1f43a7631ed7f750e36a9bba135f6212eb8c20' "$Z/e4-ext.zip" | sha256sum -c -
    unzip -o -q "$Z/e4-ext.zip" -d "$WORK"
    lean -j1 -o Box11E4Replace.olean Box11E4Replace.lean | tee Box11E4Replace.log
    grep -F "source_branch_sound_replace' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4Replace.log
    grep -F "conditional_weighted_weaken' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4Replace.log
    mkdir -p /tmp/box11-e4-output
    cp Box11E4Replace.{lean,olean,log} /tmp/box11-e4-output/
    exit 0
  fi
  lean -j1 -o Box11E4Extend.olean Box11E4Extend.lean | tee Box11E4Extend.log
  grep -F "source_branch_sound_extend' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4Extend.log
  grep -F "source_branch_sound_next' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4Extend.log
  mkdir -p /tmp/box11-e4-output
  cp Box11E4Extend.{lean,olean,log} /tmp/box11-e4-output/
  exit 0
fi

cp "$D/Box11E4Cut.lean" "$D/Box11E4HostedCut.lean" "$D/Box11E4Lift.lean" \
  "$D/TreeLift.lean" "$D/Box11Lift.lean" "$D/ExportE4Summary.lean" "$D/lift-box12.py" "$WORK/"
export LEAN_PATH="$WORK:$WORK/tree:$WORK/deps/tmp/a49-raw10-box6-probe:$WORK/deps/tmp/a49-box6-proof:$WORK/hosted/B1:$WORK/hosted/B3:$WORK/hosted/B10:$WORK/hosted/B13:$WORK/hosted/B14:$WORK/hosted/B15:$WORK/hosted/B16:$WORK/hosted/B17"
cd "$WORK"
lean --version
lean -j1 -o Box11E4Cut.olean Box11E4Cut.lean | tee Box11E4Cut.log
grep -F "cut' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4Cut.log
lean -j1 -o Box11E4HostedCut.olean Box11E4HostedCut.lean | tee Box11E4HostedCut.log
grep -F "cut' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4HostedCut.log

# Rebuild the Box12 residual tree and inject the eight E4 branch proofs as a
# source-sound external check. This gives an exact post-E4 residual census.
lean -j1 -o TreeLift.olean TreeLift.lean | tee TreeLift.log
lean -j1 -o Box11Lift.olean Box11Lift.lean | tee Box11Lift.log
lean -j1 -o tree/Box12E4.olean tree/Box12E4.lean | tee Box12E4.log
python3 lift-box12.py --work "$WORK" --e 4
lean -j1 -o LiftE4.olean LiftE4.lean | tee LiftE4.log
lean -j1 -o Box11E4Lift.olean Box11E4Lift.lean | tee Box11E4Lift.log
grep -F "source_branch_sound_e4' depends on axioms: [propext, Classical.choice, Quot.sound]" Box11E4Lift.log
lean -j1 ExportE4Summary.lean | tee ExportE4Summary.log
cp e4-residual-summary.csv "$D/e4-residual-summary.csv"

mkdir -p /tmp/box11-e4-output
tar czf /tmp/box11-e4-output/Box11E4HostedCut.tar.gz \
  Box11E4Cut.{lean,olean,log} Box11E4HostedCut.{lean,olean,log} \
  TreeLift.{lean,olean,log} Box11Lift.{lean,olean,log} \
  tree/Box12E4.{lean,olean} Box12E4.log \
  LiftE4.{lean,olean,log} Box11E4Lift.{lean,olean,log} ExportE4Summary.{lean,log} e4-residual-summary.csv
cp Box11E4HostedCut.log LiftE4.log Box11E4Lift.log ExportE4Summary.log e4-residual-summary.csv /tmp/box11-e4-output/
printf 'Accepted E4 branch artifacts: B1, B3, B10, B13, B14, B15, B16, B17\n' > /tmp/box11-e4-output/README.txt
printf 'B17 run=%s artifact=%s digest=%s\n' "$B17_RUN" "$B17_ID" "$B17_DIGEST" >> /tmp/box11-e4-output/README.txt
printf 'B14 run=%s artifact=15335525774 digest=sha256:c1ee58239a062ed9f8945c4d9f73543b2132cf5345da90c850dbcaa41d26430e\n' "$B14_RUN" >> /tmp/box11-e4-output/README.txt
printf 'B1 run=%s artifact=15337599766 digest=sha256:9aa90d372316a492dc4f8a0d25c0f9fd2ef03f7e3041ef16d846b51cc0e7fd84\n' "$B1_RUN" >> /tmp/box11-e4-output/README.txt
printf 'B3 run=%s artifact=15339085443 digest=sha256:301f9facd268e25a1dd2e238dd3a0fb31642c5395f6b4141f6f790400c505a3b\n' "$B3_RUN" >> /tmp/box11-e4-output/README.txt
printf 'B10 run=%s artifact=15338606255 digest=sha256:987c78638a9217e0af6cb73ae0f95b5fd7fd4dee0e82fadbc168953324aab564\n' "$B10_RUN" >> /tmp/box11-e4-output/README.txt
