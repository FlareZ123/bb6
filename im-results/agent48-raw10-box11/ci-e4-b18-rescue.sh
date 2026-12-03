#!/usr/bin/env bash
# Reuse the exact frozen B18 prepare and all seven successful shard groups.
# The two consistently interrupted sources get independent memory budgets.
set -euo pipefail
export B=18 E=4 EXPECTED_SOURCE_REV=b97d06081b1b65e168a25cd5ee7661a19b790a4d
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
fetch 15672204648 e58dd5ed9295b41c4c6ddb3a67b1d68086cef63c3a33947498389e39ffefcb80 "$P"
if [[ "${1:?part|join}" != join ]]; then
  export RESCUE_PART="$1" SHARD_THREADS=1
  if [[ "$1" == shard131 || "$1" == shard138 ]]; then
    j="${1#shard}"
    tar xOf "$P/prepared.tar.gz" "./E4B18Shard$j.lean" | awk 'NR<=6{print} END{print "source lines:",NR}'
  fi
  bash "$D/ci-e4-b24-split.sh" shard 1
  exit 0
fi
# Recover only accepted shard groups from the prior run, not the failed group.
while read -r i id hash; do
  fetch "$id" "$hash" "$A/box11-e4-b18-shard-$i"
done <<'ARTIFACTS'
0 15675720117 bf3d5354fd8b2890ad23c727f1e74ed63ea6345d7d3e3988cee5bdfdafcf3da3
2 15675555665 4cf7082439c524521f6601a63fb65016ea76cfdb870657a6a58d1d72ef8f5c01
3 15675586049 c4dc5fa4885681d00538d40fa8ae431c77c2d9aa1667d711275935094023a27e
4 15675610154 bc9ef4f3db034a02c495001d84f71fe45f1f4774a673319460964b677ec4624d
5 15675625506 7a69a4d1e48e0c38510d7d5d734f35203a4283ca28433bebc4a2edcf8f59dcf5
6 15674291339 ba0b7788ee409a614e77307dda50116e9dbb7ccc236e57d017a6595b26608110
7 15674103396 40124aa12172ec051c7e53f2ab96df9e992905518a3a4509e37c8ade941c11dd
ARTIFACTS
n=$(cat "$P/SHARDS")
start=$((n/8))
end=$((n*2/8))
out="$A/box11-e4-b18-shard-1"
mkdir -p "$out" /tmp/b18-rescue-merge
cursor="$start"
for part in low shard131 middle shard138 high; do
  a="/tmp/b18-rescue-parts/box11-e4-b18-rescue-$part"
  mapfile -t r < "$a/RECEIPT"
  [[ "${#r[@]}" == 5 && "${r[0]}" == 1 && "${r[1]}" == "$cursor" && "${r[3]}" == "$(cat "$P/PACKAGE.sha256")" ]]
  [[ "${r[4]}" == "$(sha256sum "$a/shards.tar.gz" | cut -d' ' -f1)" ]]
  cursor="${r[2]}"
  tar xzf "$a/shards.tar.gz" -C /tmp/b18-rescue-merge
done
[[ "$cursor" == "$end" ]]
cd /tmp/b18-rescue-merge
files=()
for ((i=start;i<end;i++)); do
  test -s "E4B18Shard$i.olean"
  files+=("E4B18Shard$i.olean" "E4B18Shard$i.log")
done
tar czf "$out/shards.tar.gz" "${files[@]}"
printf '%s\n' 1 "$start" "$end" "$(cat "$P/PACKAGE.sha256")" "$(sha256sum "$out/shards.tar.gz" | cut -d' ' -f1)" > "$out/RECEIPT"
cd "$GITHUB_WORKSPACE"
bash "$D/ci-e4-b24-split.sh" join
