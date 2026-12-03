#!/usr/bin/env bash
# Reuse the exact frozen B22 prepare and all seven successful shard groups.
# The two consistently interrupted sources get independent memory budgets.
set -euo pipefail
export B=22 E=4 RESCUE_GROUP=2 RESCUE_HEAVY_A=377 RESCUE_HEAVY_B=382 EXPECTED_SOURCE_REV=b97d06081b1b65e168a25cd5ee7661a19b790a4d
D="$GITHUB_WORKSPACE/im-results/agent48-raw10-box11"
P=/tmp/box11-b24-prepared
A=/tmp/box11-b24-shards
mkdir -p "$P" "$A"
fetch() {
  local id="$1" digest="$2" dst="$3" z="/tmp/rescue-$1.zip"
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$z"
  printf '%s  %s\n' "$digest" "$z" | sha256sum -c -
  mkdir -p "$dst"
  unzip -q "$z" -d "$dst"
}
fetch 15673717609 33e23ad7fb719e4e57a2ce3e79cf305b1180292da3ee09f4a3e34c9825dc061f "$P"
if [[ "${1:?part|join}" != join ]]; then
  export RESCUE_PART="$1" SHARD_THREADS=1
  if [[ "$1" == shard377 || "$1" == shard382 ]]; then
    j="${1#shard}"
    tar xOf "$P/prepared.tar.gz" "./E4B22Shard$j.lean" | awk 'NR<=6{print} END{print "source lines:",NR}'
  fi
  bash "$D/ci-e4-b24-split.sh" shard 2
  exit 0
fi
# Recover only accepted shard groups from the prior run, not the failed group.
while read -r i id hash; do
  fetch "$id" "$hash" "$A/box11-e4-b22-shard-$i"
done <<'ARTIFACTS'
0 15674215806 68f07d36b969777dbb2b5cb15f28ea17a33b0ef070d67d48ae6b648742043910
1 15672649495 4b6ef68d21a56abedb860b3a4aee28d095c3442fee3ce60a7019225eaf6c961d
3 15674106121 0e85c1ffadf412d9d01fa27a325b8f2f40d390ba21d324f54783dd6117f79ac0
4 15672644687 5b09ade4644a43d4d35b910db3ebb5c60b45c8862935e2c6979579fbbd8c1ebb
6 15672304753 80ec26a1c9922212049743e27db957a4895ca8b47617b244e19f156096e85d3c
7 15672764525 cfe2cb27e9183013e3cb639bbf39fd26b0f74c2c60da125fe12f0e78afd6b1cc
ARTIFACTS
: "${GROUP5_ID:?accepted group 5 artifact id}" "${GROUP5_SHA:?accepted group 5 SHA256}"
fetch "$GROUP5_ID" "$GROUP5_SHA" "$A/box11-e4-b22-shard-5"
n=$(cat "$P/SHARDS")
start=$((n*2/8))
end=$((n*3/8))
out="$A/box11-e4-b22-shard-2"
mkdir -p "$out" /tmp/b22-rescue-merge
cursor="$start"
for part in low shard377 middle shard382 high; do
  a="/tmp/b22-rescue-parts/box11-e4-b22-rescue-$part"
  mapfile -t r < "$a/RECEIPT"
  [[ "${#r[@]}" == 5 && "${r[0]}" == 2 && "${r[1]}" == "$cursor" && "${r[3]}" == "$(cat "$P/PACKAGE.sha256")" ]]
  [[ "${r[4]}" == "$(sha256sum "$a/shards.tar.gz" | cut -d' ' -f1)" ]]
  cursor="${r[2]}"
  tar xzf "$a/shards.tar.gz" -C /tmp/b22-rescue-merge
done
[[ "$cursor" == "$end" ]]
cd /tmp/b22-rescue-merge
files=()
for ((i=start;i<end;i++)); do
  test -s "E4B22Shard$i.olean"
  files+=("E4B22Shard$i.olean" "E4B22Shard$i.log")
done
tar czf "$out/shards.tar.gz" "${files[@]}"
printf '%s\n' 2 "$start" "$end" "$(cat "$P/PACKAGE.sha256")" "$(sha256sum "$out/shards.tar.gz" | cut -d' ' -f1)" > "$out/RECEIPT"
cd "$GITHUB_WORKSPACE"
bash "$D/ci-e4-b24-split.sh" join
